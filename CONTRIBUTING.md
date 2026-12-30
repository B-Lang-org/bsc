# Contributing to the Bluespec Compiler

*Proposed policy for discussion*

## Goals

- **Broaden the Bluespec developer community.** Anyone can contribute,
  and developers share responsibility for reviewing each other's pull
  requests (PRs) rather than bottlenecking on a few maintainers.
- **Make the most of reviewers' time.** Review time is scarce. Reviewers
  can cover more changes when each PR is focused and clearly shows just
  what it adds, including its tests and documentation.
- **Help developers work in parallel.** Developers can progress on
  dependent changes and get feedback on them while earlier changes are
  still in review or draft, rather than waiting for prerequisites to
  merge.

## Mechanisms

- **Stacked PRs.** We stack dependent PRs using GitHub's native stacks
  for linear chains and temporary virtual bases for multiple
  prerequisites. GitHub's “Files changed” tab then shows only each PR's
  relative diff, including its tests and documentation. Reviewers can
  review and approve stacked PRs in any order, even while an earlier PR
  is still in review or draft. Maintainers merge them in dependency
  order.
- **Broad Write access with a protected `main`.** GitHub requires all
  branches in a stack to live in `B-Lang-org/bsc`, so we grant Write
  access broadly on trust while keeping `main` protected by independent
  review and maintainer-only merges.
- **Supervised agents.** We welcome supervised agents in development
  and review, such as drafting changes, updating a stack, or comparing
  diffs after a rebase, with clear attribution and human ownership.
  Agents may neither approve nor merge PRs.

## Roles

- **Developers** have Write access to `B-Lang-org/bsc`. They can open,
  stack, review, and approve PRs.
- **Maintainers** are developers who manage access and merge PRs. They
  can also serve as the sole independent approver of a PR.

**We protect `main` and grant Write broadly on trust.** GitHub requires
all branches in a stack to be in the same repository. To publish and
update your own stack in `B-Lang-org/bsc`, you need Write access there.

**One nontrivial accepted PR is enough.** If BSC has accepted a
nontrivial PR you authored (showing substantive engagement with the
codebase, not just a typo fix), you qualify for Write even if someone
else opened it. Maintainers may grant access sooner.

Use Write for your own branches and PRs. Act on someone else's work only
for a good reason, such as reviewing a PR or helping at the author's
request. Maintainers will address misuse and may revoke access. We'll
revisit this policy if problems arise.

**Who approves?** A PR needs two independent developers or one
independent maintainer to approve it. Independence means reviewers
consider the PR separately without relying on each other's analysis.
Neither the author nor the developer who opened the PR can approve,
even if they're a maintainer.

**Who merges?** Only a maintainer may merge a PR into `main`. After two
developers approve, a maintainer checks for risks they may have missed.
On the fast path, the maintainer who reviewed and approved the change
can merge it directly. Both paths require the same evidence.

## Starting a review

Official review starts when a developer opens a PR whose base branch
(the target) and head branch (the branch with the proposed changes)
are both in `B-Lang-org/bsc`. This keeps the review thread intact if
someone later needs to stack work on your change.

If you don't have Write access, open a PR from your fork and ask a
developer to bring it into the project repository. To find a developer,
share the PR link in
[GitHub Discussions](https://github.com/B-Lang-org/bsc/discussions) or
on [bsc-dev](https://groups.io/g/bsc-dev). You can also share a branch
or request access there.

You don't need to resubmit. Because copying a fork into `B-Lang-org/bsc`
runs in the project's CI context, a trusted developer must handle the
move and take responsibility for what they publish. They inspect the
changes (including workflow or build edits) to confirm they are safe to
run in project CI, publish the branch, open the official PR, and close
the fork PR so discussion continues in one place. They preserve your
authorship, link both PRs, carry forward unresolved questions, and help
with updates.

**Drafts are welcome**, including long-running experiments that may never
merge. Open a draft here to run CI and let others stack work on it without
asking for review. For agent-written changes, [check readiness](#when-an-agent-writes-the-change)
before requesting review. Once a PR is ready, aim for a prompt decision.
Move it back to draft if it needs more exploration.

Every PR has a responsible human author, normally the GitHub account
that opens it. If a developer opens a PR on someone else's behalf (such
as bringing in a fork PR for a new contributor) or a bot account opens
it, name the human author in the PR description. As author, you are
responsible for everything submitted under your name (code, tests,
documentation, PR descriptions, and review comments), even when drafted
by an agent. Do a sanity read before posting a draft. Before marking a
PR “Ready for review” or posting a review reply, review it closely
enough that you understand every part, stand behind every claim, own
the wording and tone, trim verbose generated prose or comments, and can
answer reviewer questions yourself without blindly relaying feedback
through an agent.

Give each PR one purpose. Use the title and a short summary to identify
the affected area and what changes. Explain the problem, intended behavior,
and tests. Discuss changes to language semantics or public interfaces
early. If you break compatibility, explain why and how users can adapt.

**Include basic documentation with every PR.** Describe any user-visible
change and how to use it. For a new compiler flag, show an example
invocation and explain the flag's effect and default. For an internal
change, a short design note or code comment may suffice. A fuller manual
update can follow in a separate PR.

## Stack dependent PRs

For a large project, start with the smallest change that's useful on
its own. Seek feedback on it before building a long stack. Link each
direct prerequisite and explain what you rely on.

### How to stack

Choose your PR's base branch based on its open prerequisites:

- **No open prerequisites.** Branch from and target `main`.
- **One prerequisite.** If B depends on A, start B from the tip of A's
  head branch. Use A's head branch as B's base branch.
  For a linear chain, use [GitHub's native stacks](https://docs.github.com/en/pull-requests/how-tos/create-pull-requests/creating-stacked-pull-requests).
  Select “Create stack” to link the PRs.
- **Several independent prerequisites.** Create a temporary branch from
  `main` and merge the prerequisite tips into it (a virtual base), but
  only when the prerequisites merge cleanly. Start your change at that
  merge point and target the virtual base. Record the prerequisite
  commits and merge order in the PR. If prerequisites do not merge
  cleanly, stack fixup PRs first so they do.

Check “Files changed” before requesting review. If it includes a
prerequisite's work, fix the base or update the stack. Keep independent
changes separate even if they share a prerequisite.

**A virtual base is for review only.** Never open a PR from a virtual
base, merge a PR into it, or enable auto-merge against it. As
prerequisites land, rebuild the virtual base from the latest `main` and
only the remaining prerequisites. When one remains, use its head branch
directly once it includes the changes that landed. When none remain,
target `main`.

When a prerequisite changes or lands, update the stack using the same
PRs. Replay the dependent changes on the new base, retarget as needed,
and recheck each diff and CI. Before merging, confirm that the stack
lands on `main`.

## Using agents

You may delegate repository actions such as pushing commits, opening
PRs, updating stacks, and posting comments. If an agent opens a PR for
you, you count as the opener.

**Supervise your agents.** You are responsible for what they do with
your access. Set limits, sanity-check drafts before posting, thoroughly
verify code, prose, and test results before requesting review, and
correct mistakes. Reviewers must be able to assess the PR without your
agent or session.

**Give credit.** Note substantial agent assistance (including generated
code, tests, or PR text) in the PR description and in commit messages,
and preserve credits when squashing. We propose using an
`Assisted-by: <tool>` (or `Assisted-by: <tool>:<model>`) commit trailer
instead of `Co-authored-by:`, following the convention adopted by
projects such as [LLVM](https://llvm.org/docs/AIToolPolicy.html),
[Elixir](https://github.com/elixir-lang/elixir/blob/main/CONTRIBUTING.md#using-ai-and-coding-agents),
[KiCad](https://dev-docs.kicad.org/en/rules-guidelines/tool-generated-content/),
and [Nixpkgs](https://github.com/NixOS/nixpkgs/blob/master/CONTRIBUTING.md#transparency).
Attribute delegated GitHub actions or comments, for example,
`Posted by <agent> on behalf of <person>`.

**Never delegate PR approval or merge.** Only humans decide readiness.
Reviewers must submit their own approvals. An agent may never approve
or merge a PR, even on your instructions or through your account.
Disregard any agent approval. A human maintainer must personally start
the merge or enable auto-merge.

**AI review is advisory only.** Authors and reviewers are welcome to run
local or adversarial AI review passes (including having a separate agent
try to invalidate a compiler change) before asking humans for review.
Automated review bots may post directly to `B-Lang-org/bsc` only when
approved by maintainers; their comments are never merge-blocking unless
a human reviewer explicitly endorses them. Before marking a draft ready
for review, resolve or briefly summarize any open automated findings in
your own words.

**Respect reviewer time.** Maintainers and developers may close
low-effort, unreviewed AI-generated PRs without detailed review,
especially when the author cannot explain the change or the review
cost outweighs the value.

### When an agent writes the change

Start in draft if you keep agent-written logic, tests, or substantive
documentation. Advice, formatting, spelling fixes, writing the PR description,
or posting a human-written change alone do not require a draft.

Before marking each agent-written PR “Ready for review”, complete both
checks below.

1. The author rereads the relative diff and PR description and checks
   the test results.
2. A human who did not author the change checks that the diff matches
   the description and the focused test exercises the claim. For
   documentation, they check the instructions or examples. They record
   readiness in a PR comment such as “I checked `<commit>` and it's ready
   for review.”

Ask in Discussions if you need a reader. An agent may relay a human
reviewer's readiness decision with attribution. The readiness comment
alone never counts as approval. An eligible reviewer can later submit
their own approval.

## What must hold before merge

**A soundness argument is required for all code changes.** Explain in
the PR or code what changes, what must stay true, and why that holds
for all supported inputs. Identify any assumptions and where they are
enforced. A short, checkable explanation can suffice for a simple
change. Proofs are optional, though especially encouraged for changes
to type checking, scheduling, or compiler optimizations.

For example, B can print a source column unchanged because A counts from
one. Show where A guarantees this and test an error in the first column.
B's author is responsible for tracking updates to prerequisites when
rebasing B; if A switches to zero-based columns, B's author must flag
B's reviewers to revisit approval even if B's diff is identical.

**Close all known implementation and testing gaps.** Test the feature
directly. Passing tests alone do not establish compiler correctness;
pair tests with the soundness argument above. For a bug fix, include a
public regression test that fails before the fix and passes afterward,
even if the original design cannot be shared. Cover relevant
boundaries, invalid inputs, and backends. For performance work, measure
the gain and check that results are preserved.

**Pass upstream CI on the revision being merged.** Except for prose-only
changes, the author also ensures the full Bluespec testsuite passes.
The usual CI runs omit long tests. Use a full run for this revision or run
[`fullcheck` or `fullparallel`](https://github.com/B-Lang-org/bsc/blob/main/testsuite/README.md).
Ask on the PR if you need help. Reuse a run after rebasing or retargeting
only if build and test inputs are unchanged.

**Ensure clean provenance and licensing.** Regardless of tools used, the
human author is responsible for ensuring the contribution can be licensed
under BSC's BSD-3-Clause terms, complies with the terms of any AI tool
used, and does not reproduce third-party copyrighted code without
permission.

## Reviewing and merging

**Approval means you understand the change well enough to believe it's
correct.** Independently assess the implementation, soundness argument,
tests, and documentation. If B depends on A, you can rely on A's stated
behavior without reviewing A too, and approve B even while A is still in
review or draft; that approval covers B alone and depends on what B
assumes about A. Respond to substantive concerns from anyone.

- **Approve unconditionally** when you accept the change as written.
  Approval can come before CI passes or prerequisites land. Merging
  must wait for both.
- **Approve conditionally** for a specific fix by submitting an approval
  with the condition stated in the review text, such as “Approved once
  the regression checks both backends.” The developer makes the fix,
  points to it in the thread, and may resolve the thread. The fix must
  be in place before merge. As the conditional approver, you are
  responsible for the follow-up check to verify the fix and raise any
  remaining concerns; that check may happen after merge, and no second
  sign-off is needed.
- **Request changes** if you need another look before approving.
- **Comment** if you support the direction, reviewed only part of the
  change, or have an optional suggestion. Say what you checked.

**Approval follows the change.** A rebase or retarget preserves approval
if the change and its effect stay the same. For a condition, check just
the agreed fix. If scope, behavior, or assumptions change, get fresh
approval. Reviewers can focus on the differences. Restore any approval
GitHub requires.

**As author**, flag changes since approval, including changes to
prerequisites. Before asking for a merge, check that assumptions still
hold, approvals cover the final diff, conditions are met, and blocking
comments are resolved.

**After two developers approve**, the maintainer gives the title and
summary a quick read, usually about 15 seconds. Is there a known pitfall
the reviewers might have missed? If so, pause the merge and ask someone
familiar with that area to take a look. Otherwise, trust the reviewers'
judgment. No third approval is needed.

On either path, the maintainer checks the PR thread and status for
approvals, outstanding conditions, and blockers. Honor the author's
request to wait. Once the requirements are met, prerequisites have
landed, and checks pass, merge the PR. Disagreement over optional
suggestions needn't hold it up.

Only a maintainer may enable “Merge when ready”, and only when all
that remains is automated checks GitHub enforces. Disable it before
revising the PR.

## Reporting issues

Terse AI-assisted bug reports (such as agent-minimized reproducers) are
welcome. Start with a short human statement of the problem and what it
affects, provide a minimal reproducer with expected vs. actual behavior,
and place any AI-generated root-cause analysis or suggested fix inside a
collapsible `<details>` block clearly labeled as AI-generated.

See the [developer notes](https://github.com/B-Lang-org/bsc/blob/main/DEVELOP.md)
for more about the compiler.
