namespace SwarmLean.Cmd.Tasks

/-! The `-h` texts of task, rules and board, as argparse prints them from main.lua's parser. -/

/-- `swarm task -h`. -/
def helpTask : String :=
  "Usage: swarm task [-h] <command> ...\n\nOptions:\n   -h, --help            Show this help message and exit.\n\nCommands:\n   add                   add a task (`task add -h`: how to write its body)\n   priority              set its priority: urgent, high, medium, low or none\n   after                 set the ids it waits on\n   claim                 claim a task before you work on it; prints its body and notes\n   renew                 extend your claim on long work\n   show                  the task, its edits and its notes\n   measure               what its commits changed on its base, by directory, and files that crossed a size threshold\n   done                  finish a task whose work is on its base\n   land                  hand work that passed its checks to a lander\n   unland                a lander gives an In Review task back\n   block                 ask the human a question; the claim stays yours\n   unblock               answer a blocked task\n   release               give up your claim: back to Ready (not drop)\n   edit                  change the title or body, or --append a note\n   label                 set its labels\n   parent                set its goal parent (sub-issues), or --none\n   drop                  cancel the task\n   backlog               move a Ready or Proposed task to Backlog\n   ready                 move a Proposed or Backlog task to Ready (triage)\n   verdict               a reviewer's verdict: pass or changes (code review); ready, rewrite, fold or reject (proposals)\n   assign                reserve a task for an agent or a person"

/-- `swarm task add -h`. -/
def helpTaskAdd : String :=
  "Usage: swarm task add ([--body <body>] | [--body-file <body_file>])\n       [-h] [--after <after>] [--model <model>]\n       [--effort {low,medium,high,xhigh,max}] [-p <priority>]\n       [--base <base>] [--label <label>] [--parent <parent>]\n       ([--repo <repo>] | [--no-repo]) <title>\n\nThe body is markdown, rendered on Herdr's task page: the goal in a line, then `Done when:` and a `- ` list,\n`- ` items for steps and files, backticks for paths, commands and identifiers. Pass it with `--body-file -` and a\nheredoc, never as one `--body \"...\"` paragraph.\n\nAn agent's task is filed Proposed: no one staffs it until the communicator or the user triages it with `task ready`.\nThe communicator's and the user's are Ready.\n\nArguments:\n   title\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --body <body>         default: \n   --body-file <body_file>\n                         the body is this file's text; - reads stdin\n   --after <after>       ids it waits on: 3 or 3,5\n   --model <model>\n   --effort {low,medium,high,xhigh,max}\n           -p <priority>,\n   --priority <priority>\n                         urgent, high, medium, low or none (default medium)\n   --base <base>         branch its work lands on (default: .claude/swarm.json base, else main)\n   --label <label>       labels: ui or ui,herdr; an agent done with a task is offered startable ones sharing one\n   --parent <parent>     file it as a sub-issue of this open task (its goal parent; not the tasks you held when filing)\n   --repo <repo>         a repo it touches (repeatable; default: the folder's): a worktree in each when spawned\n   --no-repo             it touches no repo: no worktree, and only a claim or `spawn --task` staffs it"

/-- `swarm task priority -h`. -/
def helpTaskPriority : String :=
  "Usage: swarm task priority [-h] <id> <priority>\n\nArguments:\n   id\n   priority\n\nOptions:\n   -h, --help            Show this help message and exit."

/-- `swarm task after -h`. -/
def helpTaskAfter : String :=
  "Usage: swarm task after [-h] <id> [<deps>]\n\nArguments:\n   id\n   deps\n\nOptions:\n   -h, --help            Show this help message and exit."

/-- `swarm task claim -h`. -/
def helpTaskClaim : String :=
  "Usage: swarm task claim [-h] [--lease <lease>] [--force] <id>\n\nprints the body, and the notes held for the task's next owner (`swarm post '#<id>'`)\n\nArguments:\n   id\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --lease <lease>       default: 2h\n   --force               claim a Backlog or Proposed task, or one assigned to another (the communicator or the user only)"

/-- `swarm task backlog -h`. -/
def helpTaskBacklog : String :=
  "Usage: swarm task backlog [-h] --note <note> <id>\n\nMoves a Ready or Proposed task to Backlog: auto-spawn and agents asking for work skip it, and `task claim` refuses it\nwithout --force, until the communicator or the user runs `task ready`.\n\nArguments:\n   id\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --note <note>         what the task waits for"

/-- `swarm task ready -h`. -/
def helpTaskReady : String :=
  "Usage: swarm task ready [-h] <id>\n\nMoves a Proposed or Backlog task to the end of Ready (the communicator or the user only). An agent's `task add` is\nProposed until then.\n\nArguments:\n   id\n\nOptions:\n   -h, --help            Show this help message and exit."

/-- `swarm task assign -h`. -/
def helpTaskAssign : String :=
  "Usage: swarm task assign [-h] [--none] <id> [<who>]\n\nReserves a Ready, Proposed or Backlog task for an agent or a person (`human`) without claiming it: auto-spawn and the\npool skip it, and a claim by anyone else fails without --force. The communicator or the user only.\n\nArguments:\n   id\n   who\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --none                clear the assignee"

/-- `swarm task hold -h` (gone: it fails naming `task backlog`). -/
def helpTaskHold : String :=
  "Usage: swarm task hold [-h] <id>\n\ngone: `swarm task backlog <id> --note …`"

/-- `swarm task unhold -h` (gone: it fails naming `task ready`). -/
def helpTaskUnhold : String :=
  "Usage: swarm task unhold [-h] <id>\n\ngone: `swarm task ready <id>`"

/-- `swarm queue -h`. -/
def helpQueue : String :=
  "Usage: swarm queue [-h] [add <id>... [--front | --before <id> | --after <id>] | rm <id>...]\n\nReady is one ordered list: the order auto-spawn staffs in, after main red tasks. Priority never reorders it.\nWith no action: Ready in order, each with whether it is startable now, then the Backlog ids, then the Proposed ids. add moves ids to the\nend (several keep their order), or with --front, --before or --after to that place; rm moves them to the end.\nAny agent may move a task to the end; the other moves are the communicator's or the user's.\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --front               move to the front\n   --before <id>         add before this Ready, Proposed or Backlog task\n   --after <id>          add after this Ready, Proposed or Backlog task"

/-- `swarm task renew -h`. -/
def helpTaskRenew : String :=
  "Usage: swarm task renew [-h] [--lease <lease>] <id>\n\nExtends your claim on long work. watchd keeps a live holder's lapsed claim, and tells you when it lapses.\n\nArguments:\n   id\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --lease <lease>       default: 2h"

/-- `swarm task show -h`. -/
def helpTaskShow : String :=
  "Usage: swarm task show [-h] [--json] <id>\n\nthe task, its edits and its notes (`swarm post '#<id>'`); Parent, Sub-issues (done/total over all leaves below it)\nand Filed from (the tasks its filer held; not a parent)\n\nArguments:\n   id\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --json                the row and its notes as JSON, with parent, parent_title, ancestors, sub_issues and progress"

/-- `swarm task measure -h`. -/
def helpTaskMeasure : String :=
  "Usage: swarm task measure [-h] [--json] <id>\n\nThe task's commits on its base since it was created, each with the rule that matched it (trailer: `Swarm-Task: <id>`; subject: names `#<id>`; agent: its owner's `Swarm-Agent` while it held the task), then lines added and deleted per directory, renames, and files that crossed the size threshold. A subject or agent match that also carries another task's trailer is listed as ambiguous and not counted.\n.claude/swarm.json `measure`: `depth` (directory depth, default 2), `threshold` (lines, default 2000), `cmd` (a shell command run in the repo's top with SWARM_MEASURE_FROM, SWARM_MEASURE_TO and SWARM_TASK set; its output is printed).\n\nArguments:\n   id\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --json                the same as JSON"

/-- `swarm task done -h`. -/
def helpTaskDone : String :=
  "Usage: swarm task done [-h] --evidence <evidence> [--children {cancel,keep}] <id>\n\nA task with open sub-issues is refused unless --children says what becomes of them. A parent is never completed by its\nlast sub-issue: the human is told all of them are done, and it is closed with this.\n\nArguments:\n   id\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --evidence <evidence>\n                         a landing task's: a commit on the task's base (its lander closes it)\n   --children {cancel,keep}\n                         open sub-issues: cancel them too, or keep them open (they stay its sub-issues)"

/-- `swarm task land -h`. -/
def helpTaskLand : String :=
  "Usage: swarm task land [-h] --sha <sha> [--lander <lander>] <id>\n\nYour claimed task's work passed its checks at <sha>: hand it to a lander. The task is landing: no longer yours\n(take the next task or go idle) and not claimable; its --after dependants wait until it is done. Its lander, an\nagent with role lander or the communicator closes it with `task done --evidence <sha on its base>` or `task unland`.\n\nArguments:\n   id\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --sha <sha>           the commit that passed its checks\n   --lander <lander>     the agent to land it (told now); default: any lander"

/-- `swarm task unland -h`. -/
def helpTaskUnland : String :=
  "Usage: swarm task unland [-h] --why <why> <id>\n\nA lander gives a task In Review back: Ready again at priority High (Urgent stays), with why appended to its body;\nits former owner, if live, and the communicator are told.\n\nArguments:\n   id\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --why <why>           why it did not land"

/-- `swarm task block -h`. -/
def helpTaskBlock : String :=
  "Usage: swarm task block [-h] <id> <question>\n\nBlocked on the human: asks them <question>. The claim stays yours, and the answer may come back on the task.\n\nArguments:\n   id\n   question\n\nOptions:\n   -h, --help            Show this help message and exit."

/-- `swarm task unblock -h`. -/
def helpTaskUnblock : String :=
  "Usage: swarm task unblock [-h] [--answer <answer>] <id>\n\nArguments:\n   id\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --answer <answer>     default: "

/-- `swarm task release -h`. -/
def helpTaskRelease : String :=
  "Usage: swarm task release [-h] [--after <after>] <id>\n\nGives up your claim: the task goes back to Ready for its next owner (`task drop` cancels it instead).\nFirst note on it what is done, what is next and the branch (`task edit <id> --append`).\n\nArguments:\n   id\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --after <after>       ids it now waits on: 3 or 3,5"

/-- `swarm task edit -h`. -/
def helpTaskEdit : String :=
  "Usage: swarm task edit\n       ([--body <body>] | [--body-file <body_file>] | [--append <append>])\n       [-h] [--title <title>] [--model <model>]\n       [--effort {low,medium,high,xhigh,max}] [--urgent] <id>\n\nArguments:\n   id\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --title <title>\n   --body <body>\n   --body-file <body_file>\n                         replace the body with this file's text; - reads stdin\n   --append <append>     add this text to the end of the body\n   --model <model>\n   --effort {low,medium,high,xhigh,max}\n   --urgent              make the owner's notice urgent"

/-- `swarm task label -h`. -/
def helpTaskLabel : String :=
  "Usage: swarm task label [-h] <id> [<labels>] ...\n\nArguments:\n   id\n   labels                its labels from now on: ui herdr or ui,herdr; none clears them\n\nOptions:\n   -h, --help            Show this help message and exit."

/-- `swarm task parent -h`. -/
def helpTaskParent : String :=
  "Usage: swarm task parent [-h] [--none] <id> [<parent>]\n\nMakes <id> a sub-issue of <parent> (its goal parent; one parent per task), or with --none top level again. A parent with an\nopen sub-issue is a container: auto-spawn and offered work skip it. Refused: a task that is its own parent or below itself\n(a cycle), a parent that is closed.\n\nArguments:\n   id\n   parent\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --none                make it top level"

/-- `swarm task drop -h`. -/
def helpTaskDrop : String :=
  "Usage: swarm task drop [-h] [--duplicate-of <duplicate_of>] [--note <note>]\n       [--children {cancel,keep}] <id>\n\nCancels the task; with --duplicate-of it is a Duplicate of that task. A task with open sub-issues is refused unless\n--children says what becomes of them.\n\nArguments:\n   id\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --duplicate-of <duplicate_of>\n                         the original task\n   --note <note>         why\n   --children {cancel,keep}\n                         open sub-issues: cancel them too, or keep them open (they stay its sub-issues)"

/-- `swarm rules -h`. -/
def helpRules : String :=
  "Usage: swarm rules [-h] <command> ...\n\nOptions:\n   -h, --help            Show this help message and exit.\n\nCommands:\n   show                  print the rules\n   set                   set the rules every spawn's first message carries"

/-- `swarm rules show -h`. -/
def helpRulesShow : String :=
  "Usage: swarm rules show [-h]\n\nOptions:\n   -h, --help            Show this help message and exit."

/-- `swarm rules set -h`. -/
def helpRulesSet : String :=
  "Usage: swarm rules set [-h] <text> [<text>] ...\n\nSets the rules of the swarm this command acts on: every spawn's first message carries them.\n\nArguments:\n   text\n\nOptions:\n   -h, --help            Show this help message and exit."

/-- `swarm board -h`. -/
def helpBoard : String :=
  "Usage: swarm board [-h] [--all] [--json] [--by {parent}]\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --all\n   --by {parent}        group as a tree: each parent's open sub-issues under it, a parent line with done/total\n   --json                the Board's snapshot, as `swarm state --json --view board` prints it"

/-- `swarm  -h`. -/
def helpRoot : String :=
  "Usage: swarm [-h] <command> ...\n\nOptions:\n   -h, --help            Show this help message and exit.\n\nCommands:\n   spawn\n   join\n   end                   communicator: end an agent's terminal (not its worktree); checks it is idle with work landed\n   endable               exit 0 if nothing keeps the agent from being ended by watchd, else 1\n   leave\n   post\n   read\n   wait\n   ci\n   task\n   rules\n   board\n   who\n   role\n   stay\n   nudge                 type one fixed line into an agent's terminal: read your messages and continue\n   limits\n   away\n   lock\n   unlock\n   machine\n   cost\n   run\n   state\n   watch\n   watchd\n   hook"

/-- `swarm task verdict -h`. -/
def helpTaskVerdict : String :=
  "Usage: swarm task verdict [-h] [--why <why>] [--into <into>] [--body-file <body_file>] <id> <verdict>\n\nA fresh reviewer's verdict on a task it reviews (the owner of an open review task of it), or the communicator's or\nthe user's. Code review, on a task In Review: pass (it is completed) or changes --why (it is Ready again at the\nfront of the queue, the blocking items appended to its body, reserved 10 min for its implementer while that\nagent is live). Proposal review, on a Proposed task: ready, rewrite\n--body-file (its more general form; the old body is kept in a note), fold --into N (merged into open task N) or\nreject --why. Each verdict is noted on the task; the review task closes once each of its targets has one.\n\nArguments:\n   id\n   verdict               pass, changes, ready, rewrite, fold or reject\n\nOptions:\n   -h, --help            Show this help message and exit.\n   --why <why>           the reason; for changes, the blocking items, each citing file:line or a command and the rule\n   --into <into>         fold: the open task it belongs to\n   --body-file <body_file>\n                         rewrite: the new body"

end SwarmLean.Cmd.Tasks
