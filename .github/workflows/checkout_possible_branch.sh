#!/usr/bin/env bash

set -e

OWNER=$1
REPO=$2

if [ -z "$OWNER" ] || [ -z "$REPO" ] ; then
    echo "Usage: $0 <owner> <repo>"
    exit 1;
fi
    
default_checkout () {
    echo "Checkout default"
    git clone --recursive https://github.com/${OWNER}/${REPO} ../${REPO}
}

# Print the ls-remote line of branch $2 in the repo at URL $1, or nothing
# when GitHub has no such repo or the repo has no such branch. Fail when
# GitHub gives neither answer, so that a failed lookup never makes CI
# test the default checkout in place of a branch.
find_branch () {
    local code status=0
    # GitHub answers 401 for a repo that does not exist (or is private)
    code=$(curl -sS -o /dev/null -w '%{http_code}' --retry 5 --retry-all-errors \
               "$1/info/refs?service=git-upload-pack") || true
    case "${code}" in
        200) ;;
        401|404) return 0 ;;
        *)
            echo "Cannot tell whether $1 exists (HTTP status ${code})" >&2
            return 1 ;;
    esac
    git ls-remote --exit-code --heads "$1" "refs/heads/$2" || status=$?
    # Status 2: the repo has no such branch
    if [ "${status}" -ne 0 ] && [ "${status}" -ne 2 ]; then
        echo "git ls-remote failed for $1 (exit status ${status})" >&2
        return 1
    fi
}

user_branch_checkout () {
    if [ "$2" = "main" ]; then
        default_checkout
    else
        echo "Looking for branch $2 in https://github.com/$1/${REPO}"
        SEARCH_RES=$(find_branch "https://github.com/$1/${REPO}" "$2")
        echo "Result: ${SEARCH_RES}"
        if [ -z "${SEARCH_RES}" ]; then
            default_checkout
        else
            echo "Checking out user's branch"
            git clone --recursive --branch "$2" "https://github.com/$1/${REPO}" "../${REPO}"
        fi
    fi
}

if [ "${GITHUB_EVENT_NAME}" = "pull_request" ]; then
    if [ -z "${HEAD_OWNER}" ] ; then
        echo "HEAD_OWNER not defined in environment"
        echo "Set it in the workflow step to github.event.pull_request.head.repo.owner.login"
        exit 1
    fi
    user_branch_checkout "${HEAD_OWNER}" "${GITHUB_HEAD_REF}"
elif [ "${GITHUB_EVENT_NAME}" = "push" ]; then
    user_branch_checkout "${GITHUB_REPOSITORY_OWNER}" "${GITHUB_REF_NAME}"
else
    echo "GITHUB_EVENT_NAME: ${GITHUB_EVENT_NAME}"
    default_checkout
fi
