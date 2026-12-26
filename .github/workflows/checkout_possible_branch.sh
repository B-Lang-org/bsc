#!/usr/bin/env bash

set -e

OWNER=$1
REPO=$2

if [ -z "$OWNER" ] || [ -z "$REPO" ] ; then
    echo "Usage: $0 <owner> <repo>"
    exit 1;
fi

# The commit of each outside repo that CI runs when there is no
# same-named branch to use; submodules come from that commit's gitlinks.
# Only a reviewed change here moves one.
case "${OWNER}/${REPO}" in
    bluespec/Toooba)        PIN=81f926f863a591478638ee9e182ac4b6fbf86d5a ;;
    B-Lang-org/bsc-contrib) PIN=23b018ad999fb0673608b15e784a58e3512a400c ;;
    B-Lang-org/bdw)         PIN=a2d1f5affe88660e6f0895b4a63042f8fe5dde9f ;;
    *)
        echo "No pinned commit for ${OWNER}/${REPO}"
        exit 1 ;;
esac

default_checkout () {
    echo "Checkout ${OWNER}/${REPO} at pinned commit ${PIN}"
    git clone "https://github.com/${OWNER}/${REPO}" "../${REPO}"
    cd "../${REPO}"
    git -c advice.detachedHead=false checkout "${PIN}"
    git submodule update --init --recursive
    test "$(git rev-parse HEAD)" = "${PIN}"
    git submodule status --recursive
}

user_branch_checkout () {
    if [ "$2" = "main" ]; then
        default_checkout
    else
        CMD="git ls-remote --heads https://github.com/$1/${REPO} refs/heads/$2"
        echo "Trying: $CMD"
        SEARCH_RES=`$CMD || echo`
        echo "Result: ${SEARCH_RES}"
        if [ -z "${SEARCH_RES}" ]; then
            default_checkout
        else
            echo "Checking out user's branch"
            git clone --recursive https://github.com/$1/${REPO} ../${REPO}
            cd ../${REPO}
            git checkout "$2"
        fi
    fi
}

if [ "${GITHUB_EVENT_NAME}" = "pull_request" ]; then
    if [ -z "${HEAD_OWNER}" ] ; then
        echo "HEAD_OWNER not defined in environment"
        echo "use ${{ github.event.pull_request.head.repo.owner.login }}"
        exit 1
    fi
    user_branch_checkout "${HEAD_OWNER}" "${GITHUB_HEAD_REF}"
elif [ "${GITHUB_EVENT_NAME}" = "push" ] || [ "${GITHUB_EVENT_NAME}" = "workflow_dispatch" ]; then
    # workflow_dispatch also sets GITHUB_REF_NAME (the ref dispatched on),
    # so release runs dispatched on a branch pick up name-matched
    # downstream branches exactly like a push of that branch would
    user_branch_checkout "${GITHUB_REPOSITORY_OWNER}" "${GITHUB_REF_NAME}"
else
    echo "GITHUB_EVENT_NAME: ${GITHUB_EVENT_NAME}"
    default_checkout
fi
