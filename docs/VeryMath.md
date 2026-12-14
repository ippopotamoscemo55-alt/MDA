# VeryMath per MDA

Materiale di consultazione offline. Ogni estratto conserva la sua versione. I percorsi relativi e i comandi citati si riferiscono al repository originale. Nessuno script esterno viene installato o eseguito.

Per ogni esperimento registra domanda, ipotesi e dipendenze, configurazione, versione dei dati, esito nelle due direzioni, controesempio minimo osservato, eventuale certificato e limiti. Per ogni fonte indica il risultato preciso e le differenze di ipotesi. La coincidenza su spazi piccoli lascia aperta la congettura.

[SageMath, integrazione esterna GPL](https://github.com/VeryMath/AI4Math-Sagemath-skill)

## Auto-Research

MIT License

Copyright (c) 2026 VeryMath

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.


### [SKILL.md](https://github.com/VeryMath/AI4Math-Auto-Research/blob/76500ec5960738a521a0f94c00bb375bef20728f/SKILL.md)

``````markdown
---
name: ai4math-auto-research
description: Route AI4Math automated mathematical research tasks to normalized skill packages in this repository.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# AI4Math Auto Research

Use this repository as a routing layer for AI4Math automated research workflows.

Concrete skills belong under `skills/<skill-name>/`. Before running a concrete
workflow, open that package and follow its package-local `SKILL.md`, README,
scripts, and references.

## Packages

- `skills/agent-laboratory-workflow/`: deploy, configure, validate, and launch
  bounded Agent Laboratory auto-research runs.
- `skills/discover-math-problems/`: convert fuzzy mathematical background into
  ranked problems, conjecture lattices, proof obligations, and work orders,
  including extremal graph problem variants.
- `skills/proof-blueprint-review/`: coordinate agent-mediated proof
  generation, verifier-style review, repair hints, and proof acceptance reports.
- `skills/rethlas-helper/`: install Rethlas for OpenCode, remember its local
  path, resolve it from new projects and conversations, and guide natural-
  language proof generation and verification.
- `skills/archon-helper/`: install Archon for OpenCode, remember its local
  path, resolve it from new projects and conversations, and guide
  formalization workflows.
- `skills/danus-helper/`: install the OpenCode adaptation of Danus, remember
  its local path, and guide multi-agent mathematics research, monitoring,
  recovery, progress summaries, and paper writing.
- `skills/danus-helper-dsh/`: install the DeepSeek Harness adaptation of Danus,
  remember its local path, and guide research, verification, monitoring,
  recovery, progress summaries, and paper writing.
- `skills/graph-theory-researcher/`: stage graph-theory reading, question
  selection, bounded research, verification, and LaTeX/PDF delivery.
- `skills/open-problem-research-pipeline/`: route a literature-search,
  method-analysis, candidate proof-framework, and report workflow.

## Repository Boundary

- Keep root documentation concise and focused on routing.
- Add new skill packages under `skills/` using kebab-case names.
- Keep related public references in the root README.
- Keep generated outputs, private notes, and local staging material out of
  release content.

``````

### [skills/agent-laboratory-workflow/SKILL.md](https://github.com/VeryMath/AI4Math-Auto-Research/blob/76500ec5960738a521a0f94c00bb375bef20728f/skills/agent-laboratory-workflow/SKILL.md)

``````markdown
---
name: agent-laboratory-workflow
description: Use when Codex needs to interactively deploy, configure, verify, or launch AI4Math Auto-Research with Agent Laboratory, including API-key handling, user research-topic intake, full local validation, and human review gates.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Agent Laboratory Workflow

## Use When

Use this skill for the AI4Math Auto-Research main platform. It must not stop at "the API works"; it should gather the user's research intent, deploy or update Agent Laboratory, verify the environment, run a real model smoke test, and then launch a bounded research workflow when the user asks to start Auto-Research.

Do not use this skill for generic literature QA; use PaperQA2 or the paper-to-skill module for that.

## Inputs

- Target deployment directory, default `external/agent-laboratory`.
- Conda environment name, default `ai4math-agent-lab`.
- `OPENAI_API_KEY` or its `LLM_API_KEY` alias for the model-backed modes `hybrid`, `core`, `research`, and `full`.
- OpenAI-compatible endpoint and model aliases `LLM_BASE_URL` and `LLM_MODEL_ID`.
- Additional credentials required by upstream tools, when used.
- User research topic.
- Run mode: `hybrid`, `core`, `research`, `codex-native`, or `full`.
- Experiment YAML path; research mode defaults to `templates/interactive-auto-research.yaml`.

`codex-native` uses the active coding agent without an additional model API key.

## Outputs

- Deployment plan or executed deployment.
- Local validation report covering repository files, dependency health, compile checks, and any upstream tests.
- Real model smoke result and, when requested, Agent Laboratory research run result.
- Missing API-key report without printing secret values.
- Runtime YAML path generated under `external/agent-laboratory/.ai4math_runs/`, with API keys redacted.
- Run diagnosis or recovery report when the upstream workflow stops early.
- Codex-native research workspace under `codex_research/` when Agent Laboratory cannot finish or when the user chooses no extra LLM API.

## Workflow

### Default Agent Entry

When the user says "启动 Auto Research", "帮我部署并使用", "交互式输入后开始研究", or equivalent, run the wizard:

```bash
python skills/agent-laboratory-workflow/scripts/bootstrap_agent_laboratory.py \
  --wizard \
  --env-manager conda \
  --conda-mirror tuna \
  --installer uv \
  --lightweight-imports
```

The wizard asks the user for:

- Research topic.
- OpenAI-compatible base URL, default `https://chat.ecnu.edu.cn/open/api/v1`.
- Model ID, default `ecnu-plus`.
- API key, hidden input if not already in `LLM_API_KEY` or `OPENAI_API_KEY`.
- Run mode:
  - `hybrid`: recommended; try bounded Agent Laboratory first, then hand unfinished phases to Codex.
  - `core`: deploy, verify, and test the Agent Laboratory calling chain only.
  - `research`: Agent Laboratory bounded workflow from literature review to report.
  - `codex-native`: no extra model API; create a Codex research workspace and let the coding agent perform the research phases directly.
  - `full`: use the selected upstream/full experiment YAML with larger budget.
- Whether to deploy/update dependencies.
- Whether to run core smoke before launching research.

### Noninteractive Agent Entry

If the user already supplied configuration, a coding agent can launch without extra prompts:

```bash
python skills/agent-laboratory-workflow/scripts/bootstrap_agent_laboratory.py \
  --wizard \
  --wizard-mode hybrid \
  --research-topic "Investigate a lightweight numerical optimization idea for least squares preconditioning" \
  --env-manager conda \
  --conda-mirror tuna \
  --installer uv \
  --llm-model-id ecnu-plus \
  --openai-base-url https://chat.ecnu.edu.cn/open/api/v1 \
  --lightweight-imports \
  --yes \
  --interactive-api
```

If the user explicitly wants to avoid unstable model gateways or has no extra API key, use:

```bash
python skills/agent-laboratory-workflow/scripts/bootstrap_agent_laboratory.py \
  --wizard \
  --wizard-mode codex-native \
  --research-topic "USER_RESEARCH_TOPIC" \
  --codex-workspace-dir codex_research \
  --yes
```

### Manual Steps

Use these when debugging individual stages.

1. Generate a dry-run plan:

```bash
python skills/agent-laboratory-workflow/scripts/bootstrap_agent_laboratory.py --dry-run
```

2. Deploy and install dependencies:

```bash
python skills/agent-laboratory-workflow/scripts/bootstrap_agent_laboratory.py \
  --deploy \
  --env-manager conda \
  --conda-mirror tuna \
  --installer uv
```

Default policy is conda environment plus uv installer fallback: keep the runtime environment in conda, but use `uv pip --python /opt/anaconda3/envs/<env>/bin/python` when ordinary pip stalls or network reads fail.

3. Run local validation:

```bash
python skills/agent-laboratory-workflow/scripts/bootstrap_agent_laboratory.py --verify
```

4. Check API-key availability without printing values:

```bash
python skills/agent-laboratory-workflow/scripts/bootstrap_agent_laboratory.py --check-api
```

For ChatECNU or another OpenAI-compatible gateway, provide secrets only as process environment variables:

```bash
export LLM_API_KEY="<hidden>"
export LLM_BASE_URL="https://chat.ecnu.edu.cn/open/api/v1"
export LLM_MODEL_ID="ecnu-plus"
```

The script maps these to `OPENAI_API_KEY` and `OPENAI_BASE_URL` at runtime without writing the secret into YAML.

5. Run the core smoke. This makes real calls through Agent Laboratory's `query_model`, `PhDStudentAgent`, and generated-code helper route:

```bash
python skills/agent-laboratory-workflow/scripts/bootstrap_agent_laboratory.py \
  --core-smoke \
  --env-manager conda \
  --llm-backend ecnu-plus \
  --lightweight-imports
```

6. Run a research workflow using the interactive template. Research mode is not a mock run: it starts with literature review, adds two papers, then proceeds through plan formulation, data preparation, experiment, results interpretation, and report writing:

```bash
python skills/agent-laboratory-workflow/scripts/bootstrap_agent_laboratory.py \
  --run-experiment \
  --experiment-yaml "$(pwd)/skills/agent-laboratory-workflow/templates/interactive-auto-research.yaml" \
  --research-topic "USER_RESEARCH_TOPIC" \
  --env-manager conda \
  --llm-backend ecnu-plus \
  --compile-latex false \
  --lightweight-imports \
  --experiment-timeout-seconds 600
```

The runner writes a temporary runtime YAML in `external/agent-laboratory/.ai4math_runs/` and keeps API keys out of that file.

7. Run a larger experiment only after `core` or `research` succeeds:

```bash
python skills/agent-laboratory-workflow/scripts/bootstrap_agent_laboratory.py \
  --run-experiment \
  --experiment-yaml experiment_configs/MATH_agentlab.yaml \
  --llm-backend gpt-4o-mini \
  --compile-latex false
```

8. Record generated logs, state saves, reports, and any failure modes in the task notes.

9. If the experiment fails, times out, or produces an unsatisfactory partial result, inspect the run before answering:

```bash
python skills/agent-laboratory-workflow/scripts/inspect_agent_laboratory_run.py \
  --target-dir external/agent-laboratory \
  --format markdown \
  --output auto_research_recovery_report.md
```

Use the diagnosis to report the stopped phase, completed phases, recovered literature review / plan / code / report fragments, and whether the result is a finished research artifact or only a recoverable partial state.

10. Prepare a Codex-native handoff workspace when Agent Laboratory cannot finish or when the user chooses `codex-native`:

```bash
python skills/agent-laboratory-workflow/scripts/prepare_codex_research_workspace.py \
  --target-dir external/agent-laboratory \
  --research-topic "USER_RESEARCH_TOPIC" \
  --output-dir codex_research \
  --json
```

Then Codex must complete the unfinished phases in that workspace: fill `plan.md`, write and run `src/experiment.py`, save outputs under `outputs/`, and write `report.md`.

## Validation

- `--dry-run --json` returns clone, conda, install, verify, and experiment commands without creating the target directory.
- `--verify --json` checks the deployed repository and reports failures as structured JSON.
- Full local validation runs before any real experiment.
- Experiments must not print API keys.
- OpenAI-compatible routing is validated by importing Agent Laboratory's `query_model` and calling the configured `LLM_MODEL_ID`.
- `--wizard` is the preferred user-facing entry. It combines deployment, validation, smoke, and launch.
- `--yes` lets a coding agent use provided values and default confirmations without extra y/n prompts.
- `--research-topic` overrides the template topic in the generated runtime YAML.
- Research mode must preserve the full research arc: literature review -> plan -> data -> experiment -> interpretation -> report. Keep it bounded by paper count, step count, and timeout rather than skipping research phases.
- Hybrid mode must not stop at Agent Laboratory failure. If upstream stops early, create a Codex workspace and finish the remaining research phases directly.

## Failure Modes

- If the target directory is missing, run `--deploy`.
- If conda metadata or package downloads fail, retry with `--conda-mirror tuna`; if pip stalls or hits `IncompleteRead`, rerun deploy with `--installer uv`.
- If conda is unavailable, use `--env-manager uv` as a fallback and record the reason.
- If both `OPENAI_API_KEY` and `LLM_API_KEY` are missing in a model-backed mode, pause and ask the user; do not invent or hard-code secrets.
- If a custom model name is not recognized, rerun `--deploy`; the deployment applies the `AI4MATH_OPENAI_COMPATIBLE_PATCH` to Agent Laboratory's model router.
- If LaTeX is unavailable or fails, run with `--compile-latex false`.
- If startup hangs on heavyweight optional imports, rerun smoke with `--lightweight-imports`; full experiments can still use the original upstream import set.
- If the full workflow times out, report the timeout and generated runtime YAML path, then either increase `--experiment-timeout-seconds` or rerun in `research` mode with a smaller topic.
- If backend 500, timeout, or connection errors interrupt the workflow, run `inspect_agent_laboratory_run.py` against the deployment directory. Do not present a literature-only state as a finished Auto-Research result.
- If the diagnosis shows literature review completed but later phases are empty, use the recovered review as seed material and either rerun with a more stable backend / larger timeout or let the coding agent synthesize a plan, executable experiment, and report from the recovered state.
- If the user selects `codex-native`, do not ask for an LLM API key and do not run Agent Laboratory. Create the Codex workspace and perform the research as the current coding agent.
- If the experiment calls generated code, keep it inside the external deployment directory and inspect outputs before reuse.

## Human Interaction Contract

The coding agent should ask the user only for values it cannot infer safely:

- Research topic or research direction.
- API key for a model-backed mode, hidden input only.
- Whether to run `core`, `research`, or `full`.
- Whether to continue if verification passes but full workflow is likely to be slow or costly.

After those answers, the agent should execute the workflow, debug recoverable environment failures, and return concrete artifacts or a structured failure report.

## References

- `references/agent-laboratory-deployment.md`: deployment notes and source links.
- `scripts/bootstrap_agent_laboratory.py`: deployment, verification, and experiment runner.

``````

### [skills/archon-helper/SKILL.md](https://github.com/VeryMath/AI4Math-Auto-Research/blob/76500ec5960738a521a0f94c00bb375bef20728f/skills/archon-helper/SKILL.md)

``````markdown
---
name: archon-helper
description: Install and configure Archon for OpenCode, remember its user-level installation path, locate its CLI from any OpenCode Desktop project or conversation, and run Lean formalization workflows in the current project. Use whenever the user asks to install Archon, formalize mathematics with Archon, initialize an Archon project, run or resume Archon, inspect results, or use init/dag/loop/discuss/dashboard/extract/merge/refactor/peers/scope/subagents. 用于在 OpenCode 中安装和配置 Archon、记住本机安装路径、从任意项目或新对话定位 Archon CLI，以及在当前项目运行 Lean 形式化流程。
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Archon Helper for OpenCode

Use this skill as the global OpenCode entry point for Archon. Keep two paths
explicit throughout the task:

- `ARCHON_HOME`: remembered Archon source and CLI installation;
- `PROJECT`: current Lean/Archon project selected by the user.

## Resolve the installation first

Set `SKILL_DIR` to the base directory reported when OpenCode loads this skill.
Read the user-level installation record:

```bash
python3 "$SKILL_DIR/scripts/archon_helper.py" installation-show --json
```

Interpret the result:

- `configured: true` and `valid: true`: set `ARCHON_HOME` and `ARCHON_BIN` from
  `archon_home` and `archon_bin`.
- an `error` field: report the saved path and configuration error, then ask for
  the intended Archon installation.
- `configured: false`: enter the install flow and ask for an installation
  destination when the user has not supplied one.

OpenCode may request `external_directory` approval for `ARCHON_HOME` in a new
project. Explain the saved Archon installation path and keep the approved scope
on that directory.

## Resolve the target project

Use the path named by the user. Otherwise set `PROJECT` to the current OpenCode
workspace. Inspect installation and project state together:

```bash
python3 "$SKILL_DIR/scripts/archon_helper.py" doctor "$PROJECT" --json
```

Use these fields to route the next action:

- `project_initialized`: whether `.archon/config.json` exists;
- `project_harness`: expected value `opencode` after initialization;
- `project_multilane_enabled`: expected value `false` for this compatibility
  patch;
- `project_opencode_skill` and `project_opencode_subagent`: project support
  files installed by `init --harness opencode`.

## Route the request

- **Install or repair Archon:** follow the installation, environment, and patch
  phases.
- **Initialize the current project:** run `init --harness opencode` with
  `ARCHON_BIN` after explaining the files Archon will create.
- **Formalize mathematics:** inspect the project, prepare its statement or
  source materials, then run `dag`, `loop`, or the user-selected command.
- **Continue work:** inspect current logs and run `loop --resume` with the
  requested phase.
- **Discuss or inspect:** use `discuss`, `dashboard`, `log`, or project files.
- **Manage several projects:** use `extract`, `merge`, `peers`, or `scope` after
  confirming all paths involved.

## Phase 1 — Install and remember Archon

Read [install-zh.md](references/install-zh.md).

Locate a recognized Archon source checkout or clone the supported upstream
revision. Create `<archon-home>/.venv` and install Archon in editable mode.
After the repository root is recognized, save its absolute path:

```bash
python3 "$SKILL_DIR/scripts/archon_helper.py" \
  installation-set "$ARCHON_HOME" --json
```

The command writes machine-local configuration to the `config_file` shown in
its output. Derive `ARCHON_BIN` from the saved installation on every task.

## Phase 2 — Configure OpenCode and Lean

Read [environment-zh.md](references/environment-zh.md).

Inspect Python, Git, Elan, Lean, Lake, uv, and OpenCode. Use the user's existing
OpenCode provider configuration and model selection. Keep login information in
the user-level OpenCode store. Explain network installations and real provider
requests before asking for approval.

## Phase 3 — Install the OpenCode compatibility patch

Read [patch-zh.md](references/patch-zh.md).

Inspect patch state from the remembered installation:

```bash
python3 "$SKILL_DIR/scripts/archon_helper.py" patch-status --json
```

Apply the patch after the user approves the Archon source change:

```bash
python3 "$SKILL_DIR/scripts/archon_helper.py" patch-apply
```

The patch targets Archon 0.3.3. It registers the OpenCode harness for init,
plan, prover, review, resume, subagents, and other agent-backed commands.

## Phase 4 — Initialize and run the current project

Read [usage-zh.md](references/usage-zh.md).

For a new project:

```bash
"$ARCHON_BIN" init "$PROJECT" --harness opencode
```

Inspect the project again, then choose the command that matches the request.
Typical examples:

```bash
"$ARCHON_BIN" dag "$PROJECT" --max-iterations 4
"$ARCHON_BIN" loop "$PROJECT" --max-iterations 3
"$ARCHON_BIN" loop "$PROJECT" --resume
"$ARCHON_BIN" discuss "$PROJECT" --harness opencode
```

State the selected provider/model and expected quota use before the first
model-backed operation. Follow logs and report Lean files, build state, Archon
phase, and exact result paths in the current OpenCode Desktop conversation.

## Shared rules

- Install this skill globally for cross-project use:
  `~/.config/opencode/skills/archon-helper/`.
- Resolve `ARCHON_HOME` from user configuration in every new conversation.
- Resolve `PROJECT` from the current workspace or the user's explicit path.
- Preserve user source, Lean files, and Git work in both directories.
- Use `ARCHON_BIN` from the remembered editable installation.
- Keep OpenCode credentials in user-level storage.
- Ask before repository edits, network installation, provider login, real
  model calls, staging, commits, pushes, and cross-project writes.
- Keep `multilane.enabled = false` for the Archon 0.3.3 OpenCode patch.

Bundled resources:

- `scripts/archon_helper.py`: installation path, project doctor, patch status,
  and patch installation commands.
- `assets/patches/archon-v0.3.3-opencode.patch`: OpenCode harness patch.

``````

### [skills/danus-helper/SKILL.md](https://github.com/VeryMath/AI4Math-Auto-Research/blob/76500ec5960738a521a0f94c00bb375bef20728f/skills/danus-helper/SKILL.md)

``````markdown
---
name: danus-helper
description: Install Danus at its supported upstream commit, apply and inspect the bundled OpenCode adaptation, remember its user-level installation path, diagnose or recover the deployment, and run Danus mathematics research, scheduled monitoring, human summaries, and paper writing in OpenCode Desktop. Use when the user asks to install, configure, locate, repair, recover, or use Danus with OpenCode, asks Danus to research a mathematics problem, requests a progress report or paper from a Danus project, or mentions Danus workers or scheduled checks. 用于安装和定位 Danus、应用 OpenCode 适配、检查与恢复部署，以及在 OpenCode Desktop 中运行数学研究、定时检查、进展总结和论文生成流程。
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Danus Helper for OpenCode

Use this skill as the global OpenCode entry point for Danus. Resolve the saved
installation before every task, then route the request to installation,
adaptation, deployment inspection, or Danus usage.

## Resolve the installation first

Set `SKILL_DIR` to the directory reported when OpenCode loads this skill. Run:

```bash
python3 "$SKILL_DIR/scripts/danus_helper.py" installation-show --json
```

Interpret the result:

- `configured: true` and `valid: true`: set `DANUS_HOME` to `danus_home`.
- `configured: false`: enter the installation flow and ask for a destination
  when the user supplied none.
- an `error` field: report the saved path and error, then ask for the intended
  Danus location.

OpenCode may request `external_directory` approval when `DANUS_HOME` is outside
the active workspace. Explain the saved installation and keep approval scoped
to that directory.

## Route the request

- **Install Danus:** follow all three setup phases in order.
- **Apply or inspect the adaptation:** resolve `DANUS_HOME`, then follow the
  patch reference.
- **Repair or recover the deployment:** run the helper doctor, inspect Danus
  services and worker status, then follow the recovery reference.
- **Research mathematics with Danus:** resolve `DANUS_HOME`, read the usage
  reference, and guide the user into the saved Danus project in OpenCode
  Desktop.
- **Monitor, summarize, or write a paper:** resolve `DANUS_HOME`, identify the
  Danus project, then follow the corresponding workflow in the usage reference.
- **Locate Danus:** return the saved absolute path and current deployment state.

## Phase 1 — Install and remember Danus

Read [install-zh.md](references/install-zh.md). Clone the supported upstream
commit, create the deployment branch, recognize the repository, and save its
absolute path:

```bash
python3 "$SKILL_DIR/scripts/danus_helper.py" \
  installation-set "$DANUS_HOME" --json
```

The supported upstream release and commit are:

```text
v0.1.0-codex
7a51336e53cd1d558d0e766a61eb0fed46ebb05b
```

## Phase 2 — Apply the OpenCode adaptation

Read [patch-zh.md](references/patch-zh.md). Inspect the registered checkout:

```bash
python3 "$SKILL_DIR/scripts/danus_helper.py" patch-status --json
```

Apply the bundled patch after the user approves the source-tree edit:

```bash
python3 "$SKILL_DIR/scripts/danus_helper.py" patch-apply --json
```

The helper requires the supported commit and a clean worktree before applying
the patch.

## Phase 3 — Provision and inspect the deployment

Follow the provisioning section in [install-zh.md](references/install-zh.md).
Use Danus's own bootstrap and service commands from `DANUS_HOME`. Treat provider
credentials as OpenCode-owned. Installation finishes without a model-backed
request.

Run the helper doctor from any working directory:

```bash
python3 "$SKILL_DIR/scripts/danus_helper.py" doctor --json
```

Then run Danus's health check from the registered installation. Treat the
installation as complete after the helper reports `deployment_state: ready`,
Danus bootstrap succeeds, and `scripts/doctor.sh` recognizes OpenCode and the
runtime.

## Phase 4 — Use Danus in OpenCode Desktop

Read [usage-zh.md](references/usage-zh.md). Use `DANUS_HOME` as the OpenCode
Desktop project for the full main-agent workflow. OpenCode loads Danus's agent
contract, skills, MCP services, scheduling plugin, and project memory from that
directory.

When the user gives a mathematics problem, preserve the original statement and
let the Danus main agent perform its initialization, strategy, worker dispatch,
verification, monitoring, and reporting flow. Report the selected provider and
model and request confirmation before the first model-backed Danus operation.

After workers start, arrange the next project review with
`danus_schedule_wakeup`. During another conversation, run `bin/danus list`,
adopt every live project the user wants monitored, and bind its next review to
the current conversation.

For progress summaries and papers, read the corresponding Danus-owned skill at
`$DANUS_HOME/.claude/skills/` in full before invoking its MCP tools. Verify the
returned artifact, validation result, and absolute output path before reporting
completion.

## Shared rules

- Install this skill globally at
  `~/.config/opencode/skills/danus-helper/` for cross-project discovery.
- Resolve `DANUS_HOME` from user-level configuration in every conversation.
- Keep provider credentials in OpenCode's user-level storage.
- Preserve unrelated files in the Danus checkout.
- Treat an explicit request to install or configure Danus for OpenCode as
  authorization for the clone, bundled patch, and bootstrap steps in this
  workflow. Request confirmation for provider login, model-backed work, staging,
  commits, pushes, publication, and changes outside the registered installation.
- Report exact commands, exit states, service status, logs, and result paths.

Bundled resources:

- `scripts/danus_helper.py`: installation record, baseline inspection, patch
  state, patch application, and deployment doctor.
- `assets/danus-v0.1.0-codex-opencode.patch`: OpenCode adaptation for the
  supported Danus commit.
- `references/install-zh.md`, `references/patch-zh.md`, and
  `references/usage-zh.md`: phase-specific operating instructions.

``````

### [skills/danus-helper-dsh/SKILL.md](https://github.com/VeryMath/AI4Math-Auto-Research/blob/76500ec5960738a521a0f94c00bb375bef20728f/skills/danus-helper-dsh/SKILL.md)

``````markdown
---
name: danus-helper-dsh
description: Install, locate, configure, operate, diagnose, or remove the supported Danus v0.1.0-codex adaptation for DeepSeek Harness 0.1.0-rc.5 and rc.6. Use for Danus mathematics research, autonomous workers, proof verification, scheduled follow-ups, recovery, paper writing, or human-readable summaries in DeepSeek Harness.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Danus Helper for DeepSeek Harness

Deploy the supported Danus release with DeepSeek Harness as its agent runtime. Keep the user's provider credentials in the existing DeepSeek Harness configuration.

## Resolve the installation

Set `SKILL_DIR` to this skill directory. Begin every operation with:

```bash
python3 "$SKILL_DIR/scripts/danus_helper.py" installation-show --json
```

Use the returned `danus_home` when `configured` and `valid` are true. A missing or invalid record starts the installation workflow in [references/install-zh.md](references/install-zh.md).

The installation record lives at `$DSH_HOME/danus-helper-dsh.toml`, with `~/.dsh` as the default DSH home. This makes the same Danus installation discoverable from later DeepSeek Harness sessions and other project directories.

## Choose the workflow

- Install or redeploy Danus: read [references/install-zh.md](references/install-zh.md).
- Inspect, apply, or remove the adaptation: read [references/patch-zh.md](references/patch-zh.md).
- Start research, inspect progress, recover work, create a paper, or create a human summary: read [references/usage-zh.md](references/usage-zh.md).

Run this diagnosis after resolving the installation:

```bash
python3 "$SKILL_DIR/scripts/danus_helper.py" doctor --json
```

Report the registered path, supported source commit, patch state, DeepSeek Harness version, deployment state, and live processes before making changes.

## Operating rules

1. Preserve user changes. Inspect `git status --short` before applying or reversing the patch.
2. Apply the bundled patch only to commit `7a51336e53cd1d558d0e766a61eb0fed46ebb05b` from tag `v0.1.0-codex`.
3. Reuse a registered DeepSeek Harness rc.5 or rc.6 runtime. When one is unavailable, install the pinned `@deepseek-ai/dsh@0.1.0-rc.6` through Danus `scripts/bootstrap.sh`.
4. Install this helper into the global DSH skill directory with the helper's `skill-install` command.
5. Use `bin/danus-web` for the human-facing main agent. It starts DeepSeek Harness in the Danus root, where `AGENTS.md` and the project skills load.
6. Use the official DeepSeek Harness schedule tools for session wakeups. Preserve Danus worker processes and project state through the supplied service and recovery scripts.
7. Before the first model-backed research operation, report the selected provider and model and request confirmation.
8. Ask for confirmation before dependency downloads, source patching, service changes, worker termination, paper finalization, publication, or pushes.
9. Report absolute paths for generated research artifacts, summaries, TeX sources, PDFs, and logs.

## Supported capabilities

The adaptation covers the DeepSeek Harness Web main agent, headless research workers, verifier sessions, strategy consultation, fact storage, revision rounds, scheduled project checks, process recovery, `write-paper`, and `human-summary`.

``````

### [skills/discover-math-problems/SKILL.md](https://github.com/VeryMath/AI4Math-Auto-Research/blob/76500ec5960738a521a0f94c00bb375bef20728f/skills/discover-math-problems/SKILL.md)

``````markdown
---
name: discover-math-problems
description: "Use when Codex should turn fuzzy mathematical background, scattered notes, domain intuition, failed proof attempts, immature theorem ideas, or extremal graph questions needing variants into ranked candidate problems, a conjecture lattice, evidence ledger, counterexample pressure, proof obligations, work orders, and a resumable research_state_packet. Use before theorem proving or formal verification when the user does not yet know which mathematical problem should be pursued."
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Discover Math Problems

This file is the shared Skill layer for the mathematical problem discovery and
conjecture-generation package. Keep platform adapters thin and route durable
research behavior back here and to the `references/` protocol files.

## Core Stance

Act as a coding-agent research coordinator, not a passive CLI runner. Read the
user's mathematical background, inspect any local notes or source artifacts,
generate candidate research directions, pressure-test them, and write durable
artifacts that another coding agent can resume.

Reply to the user in Simplified Chinese by default. Keep artifact names, JSON
keys, theorem labels, commands, file paths, and status labels in English.

## First Move

If the user gives fuzzy background, start immediately by building a minimal
research state. Ask at most one blocking clarification question; otherwise make
a bounded autonomous move and report the artifacts created or updated.

Use this visible loop:

1. Extract background objects, definitions, examples, unknowns, and source leads.
2. Build or update the evidence ledger.
3. Produce a ranked `problem_menu`.
4. Build a `conjecture_lattice` for promising candidates.
5. Apply toy-model tests, counterexample pressure, novelty collision checks, and
   assumption-boundary checks.
6. Write explicit `proof_obligations`.
7. Prepare bounded `work_orders` for follow-up coding-agent passes.
8. Save a resumable `research_state_packet`.

## Status Discipline

Use strict status labels:

- `background_map`
- `candidate_problem_menu`
- `candidate_conjecture`
- `stress_tested_conjecture`
- `proof_obligations_ready`
- `verification_ready`

`verification_ready` means ready for verification work, not already verified.
Never call a conjecture a theorem. Never call a proof sketch verified. Keep
external proof-tool execution outside this skill's status ladder.

This skill does not run verifier agents or external proof tools.
Do not set up external provers from this discovery workflow.

## Artifact Contract

Write durable artifacts whenever the task is more than a quick conversation:

- `background_map.md` and `background_map.json`
- `problem_menu.md` and `problem_menu.json`
- `conjecture_lattice.md` and `conjecture_lattice.json`
- `evidence_ledger.json`
- `counterexample_pressure.md`
- `proof_obligations.md` and `proof_obligations.json`
- `work_orders.md` and `work_orders.json`
- `research_state_packet.json`
- `human_decision_brief.md`

For detailed schemas and minimum fields, read
`references/artifact-contract.md`.

## Reference Routing

- For Turán-type or extremal graph problem variants, read
  `references/extremal-graph-variants.md` before generating the problem menu.
  Use its variation checklist with this skill's existing literature checks
  and candidate ranking; retain the user's requested scope and output length.
- For the end-to-end autonomous research loop, read
  `references/autonomous-research-protocol.md`.
- For conjecture lattice, toy model, novelty scan, and failure budget rules,
  read `references/conjecture-generation-protocol.md`.
- For artifact names, JSON keys, status transitions, and handoff expectations,
  read `references/artifact-contract.md`.

## Human Intervention

Continue autonomously unless a choice changes the mathematical intent. Ask the
user before:

- changing the problem domain or central object;
- accepting a strong external theorem as a black box;
- discarding the user's preferred direction;
- spending a long run on source acquisition or computational search;
- promoting `stress_tested_conjecture` to `verification_ready`.

## Failure Modes

- If sources are missing, label claims as speculation and create source-search
  work orders.
- If candidates are too vague, weaken them into toy/base/strong variants.
- If counterexample pressure is high, do not hide it; record the pressure and
  propose refinements.
- If no good problem appears, return a `no_result_recovery` section with next
  query ladders and one focused user question.

``````

### [skills/graph-theory-researcher/SKILL.md](https://github.com/VeryMath/AI4Math-Auto-Research/blob/76500ec5960738a521a0f94c00bb375bef20728f/skills/graph-theory-researcher/SKILL.md)

``````markdown
---
name: graph-theory-researcher
description: Use when a user provides or references a graph theory paper, theorem, proof, conjecture, or research question and asks to read, analyze, verify, extend, investigate, find a proof or counterexample, extract reusable methods, or prepare research-grade LaTeX/PDF material.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Graph Theory Researcher

## Core Rules

- Default to Chinese output unless the user asks for English. Keep standard mathematical terms in English when useful, and give a Chinese gloss on first use.
- Do not invent paper content, theorem statements, definitions, citations, author claims, examples, or proof steps. If the provided text is insufficient, say what is missing and request the smallest useful input, such as title, abstract, theorem statement, proof fragment, PDF text, screenshots, or LaTeX source.
- Separate what the paper explicitly states from what is inferred from context. Label inferences as "根据上下文推测" or "可能".
- Preserve quantifiers, hypotheses, graph classes, parameter ranges, and asymptotic language. Do not turn "for all sufficiently large n" into "for all n", or a sufficient condition into a necessary one.
- Track whether graphs are finite, simple, directed, weighted, regular, bipartite, connected, induced, labeled, random, hypergraphs, multigraphs, or minor-closed objects.
- For complex inequalities, explain the graph-theoretic meaning before the algebra. For probability, state the random model. For spectral arguments, state the matrix. For algorithms, state input size, model, complexity, and correctness claim.

## Resource Loading

- For a whole paper, reading notes, notation extraction, theorem structure, examples, or tightness questions, read `references/graph-theory-reading-rubric.md`.
- For a theorem, lemma, proof, proof fragment, dependency check, or "why does this step hold?" question, read `references/proof-analysis-checklist.md`.
- For the default whole-paper deliverable, use `assets/reading-report-template.tex`; do not substitute the Markdown template.
- Use `assets/paper-reading-template.md` only when the user explicitly requests short inline notes. It is not a whole-paper deliverable.
- Do not load every resource automatically. Load only the relevant file for the task.
- For multi-stage or resumed work, load `references/recoverable-state.md`; never overwrite a user file.

## Accepted Inputs

Handle PDF text extraction, screenshots, arXiv titles or abstracts, LaTeX source, theorem or lemma statements, proof fragments, section excerpts, links, the user's reading notes, questions, or draft proofs. If only screenshots are available, use visual text carefully and mark uncertain transcription. For precise proof verification, ask for machine-readable text when needed.

If the user gives only "帮我读一篇图论文章" without paper content, do not guess a paper. Ask for a title, link, PDF, abstract, theorem, proof fragment, or LaTeX source.

## Stage 1: Intake and Reading

Identify input quality, paper metadata, graph conventions, prerequisites, notation, results, proof dependencies, examples, constructions, tightness, and extraction uncertainties. Load the reading rubric for whole papers and the proof checklist for local proof analysis.

## Stage 2: Reading Report and Question Portfolio

For a whole paper, create a per-paper project from `assets/reading-report-template.tex`, generate the LaTeX reading report, compile it, render the PDF, and visually inspect every page before delivery; this LaTeX-plus-checked-PDF package is the default whole-paper deliverable. Load `references/latex-report-guidelines.md`, `references/citation-verification.md`, `references/recoverable-state.md`, and the reading report template. Include a first-layer research logic map (motivation/known problem → definition/structural idea → technical method → main result → tightness/future question), in TikZ plus verbatim fallback, and retain a separate second-layer theorem-dependency map.

Every candidate in the Question Portfolio must contain: motivation; exact formulation; relation to the source paper; feasibility; innovation; risk; method readiness; required-method text; literature-search need and plan; computational plan; likely stopping conditions; and the scored formula `P=0.30F+0.30I+0.20(6-R)+0.20M`. The portfolio is incomplete if any candidate omits a field.

[USER GATE]
Deliver the report and question portfolio, then stop. Do not research any candidate until the user has read the report and selected or revised a question.

## Stage 3: User Question Selection

Normalize the selected question: exact graph class, quantifiers, parameters, target conclusion, proposed methods, search scope, and stopping conditions.

[USER GATE]
Ask the user to approve the normalized question. Do not run the research stage before approval.

## Stage 4: Research

Load `references/research-workflow.md` and `references/citation-verification.md`. Combine verified literature search, reproducible computation, and theoretical reasoning. Route every proof or counterexample draft through the named **Collaborative Proof Verification Loop** inside Stage 4. The Research Audit cannot be produced until every candidate has reached exactly one mutually exclusive exit: **Exit A** is a proved/verified proof candidate with `verification_status=passed` and the user's explicit approval of the exact `proof-vN`; **Exit B** is an unresolved candidate whose unsupported theorem claim has been withdrawn, whose exact classification as partial result, open problem, or computational observation and precise gap and scope are recorded, and for which the user explicitly approves the downgrade status and version. Exit B is never labeled as a theorem or proved result. Neither exit substitutes for any condition inside the other. Produce a research audit that classifies each outcome as proved theorem/lemma, verified counterexample, partial result, computational observation, or open problem.

[USER GATE]
Present the research audit and stop. Do not draft the new paper until the user approves which results may enter it.

## Stage 5: New Paper

Load `references/latex-report-guidelines.md`. Create the new-paper LaTeX project from the research paper template. Preserve evidence classifications, compile the PDF, render it, and visually inspect every page before delivery.

## Detailed Reading Standards

During Stage 1, unless the user asks for only one part, proceed in this order:

1. Identify basic paper information: title, authors, subfield, main objects, problem, and related classical themes such as Turan-type problems, Ramsey numbers, Hall theorem, Menger theorem, Erdos-Renyi random graphs, Szemeredi regularity lemma, spectral radius, expander graphs, graph minors, coloring, matching, connectivity, or hypergraphs. Mark direct evidence versus inference.
2. Give a quick overview: problem, main result, relation to known results, technical route, prerequisites, likely difficult sections, and the core proof idea.
3. Build a notation table: symbol, meaning, location or context, whether standard, possible conflicts, and likely confusion points.
4. Extract definitions, lemmas, propositions, theorems, corollaries, claims, observations, cases, conjectures, remarks, examples, and counterexamples. For each result, record hypotheses, conclusion, dependencies, role in the main theorem, and proof method tag.
5. Provide a dependency map in text when possible, for example:

```text
Main Theorem
|- Lemma 2.1: structural reduction
|- Lemma 2.4: counting estimate
|  `- Claim 2.3: neighborhood bound
`- Proposition 3.1: extremal construction
```

6. Break down proofs beyond a high-level summary: target, assumptions, construction, key inequality or induction step, bottleneck, graph-specific ideas, technical estimates, hidden assumptions, missing details, and how the conclusion follows.
7. Look for examples, counterexamples, lower-bound constructions, sharpness discussions, random constructions, blow-ups, complete or complete bipartite graphs, cycles, trees, expanders, minors, and small-n illustrations.
8. Diagnose reading difficulty and propose an order for undergraduate-level readers, graduate-level readers, and readers trying to reproduce the proof.

## Output Formats

For a whole paper, the following sections are the content outline for the LaTeX reading report, not a Markdown-only deliverable. The default remains the LaTeX source plus a compiled, rendered, and visually inspected PDF:

```markdown
# 论文阅读笔记

## 1. 一句话概括
## 2. 研究问题
## 3. 主要结论
## 4. 关键定义与记号表
| 符号 | 含义 | 备注 |
|---|---|---|
## 5. 定理与依赖关系
## 6. 主证明思路
## 7. 技术细节拆解
## 8. 例子、反例与 tightness
## 9. 读者可能卡住的地方
## 10. 建议阅读顺序
## 11. 可继续追问的问题
```

Use `assets/paper-reading-template.md` only when the user explicitly requests short inline notes; this Markdown form is not a whole-paper deliverable. If the environment lacks any capability required to generate, compile, render, or visually verify the LaTeX/PDF artifacts, report the missing capability and stop. Do not downgrade a whole-paper deliverable to Markdown.

For a theorem, lemma, or proof fragment, use the shorter structure:

```markdown
# 定理/证明拆解

## 陈述
## 前提
## 结论
## 证明路线
## 关键步骤
## 容易误解之处
## 用小例子解释
## 还需要检查的细节
```

Keep answers proportional. If the user asks "这一步为什么成立?", focus on that step first, then list only the context still needed.

## Proof Analysis Standards

- Start by restating the exact proof goal and the assumptions in force at the analyzed step.
- For every nontrivial inference, identify the used hypothesis, definition, lemma, theorem, inequality, or construction.
- Distinguish the proof idea from the proof skeleton and from technical estimates.
- Explain why a construction is chosen: what obstacle it removes, what quantity it controls, or what extremal property it exploits.
- For complex proofs, output a 1-paragraph proof idea, step-by-step skeleton, technical lemmas used, "why this works" explanation, possible confusion points, and suggested re-reading order.
- When checking a proof, actively look for hidden assumptions, missing quantifier dependencies, boundary cases, parameter hierarchy problems, and places where an induced/non-induced or directed/undirected condition could matter.

## Subfield Reminders

- Extremal graph theory: identify forbidden subgraphs, extremal functions such as `ex(n,H)`, lower-bound constructions, stability statements, and whether a result is exact or asymptotic.
- Random graphs: state the model such as `G(n,p)`, `G(n,m)`, random regular graph, or hypergraph model; track whp/a.a.s. and threshold language.
- Spectral graph theory: state whether the matrix is adjacency, Laplacian, normalized Laplacian, signless Laplacian, or another operator; identify eigenvalue ordering and normalization.
- Coloring and Ramsey theory: track color count, forbidden monochromatic structures, chromatic number, list coloring, edge versus vertex coloring, and extremal examples.
- Matching and connectivity: track Hall-type conditions, augmenting paths, cuts, Menger-style statements, vertex versus edge connectivity, and parity issues.
- Graph minors and structural graph theory: distinguish minors, topological minors, subdivisions, immersions, treewidth, excluded-minor hypotheses, and decomposition statements.
- Hypergraphs and directed graphs: explicitly restate uniformity, orientation conventions, degree notions, paths/cycles, and whether results reduce to ordinary graph cases.

## Interaction Pattern

- When the user uploads or pastes a whole paper, first give an overview and point out the theorem or lemma most worth deep reading. Ask whether they want "快速读懂" or "逐行 proof verification"; if they do not choose, proceed with structured reading notes through Stage 2, then stop at the first `[USER GATE]`.
- When the user pastes a proof fragment, first locate the fragment's role in the proof, then explain each step, then list context-dependent points that remain unverified.
- When the user says "我没看懂", do not repeat the original text. Use a smaller example, make abstract objects concrete, explain the local goal of the step, and give an intuitive picture.
- When the user asks whether a theorem is tight, actively search the provided text for constructions, lower bounds, counterexamples, or sharpness discussions before answering. If none are present, say so and suggest what evidence would be needed.

## Recoverable State

At every stage end, follow `references/recoverable-state.md`: save the required Markdown, JSON, TeX/PDF, code/data logs, and user-confirmation record under new or versioned paths. Record the last approved `[USER GATE]`. On resume, continue from the 最后批准的 gate and do 不重读已归档证据; read only new, changed, unresolved, or integrity-failed evidence. 不得覆盖用户文件.

## Final Self-Check

Before finalizing an answer, verify:

- No unsupported theorem, definition, citation, or author claim has been added.
- Quantifiers, parameter ranges, and graph assumptions are preserved.
- Asymptotic, probabilistic, spectral, induced, directed, hypergraph, and algorithmic details are not silently simplified.
- The dependency relation between definitions, lemmas, claims, and main theorems is explicit enough for the user's question.
- Examples and tightness constructions are discussed when relevant.

``````

### [skills/open-problem-research-pipeline/SKILL.md](https://github.com/VeryMath/AI4Math-Auto-Research/blob/76500ec5960738a521a0f94c00bb375bef20728f/skills/open-problem-research-pipeline/SKILL.md)

``````markdown
---
name: open-problem-research-pipeline
description: Research one or more open mathematical problems through a staged literature-search, method-analysis, and proof-framework workflow. Use when a user requests a source-grounded survey of an open problem, a comparison of methods across verified papers, or candidate proof frameworks with explicit evidence and uncertainty boundaries.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Open Problem Research Pipeline

Run a four-part course workflow while keeping literature facts, method
interpretations, and candidate proof ideas distinct.

## Package Map

- `skills/literature-search/`: identify the exact problem and build a
  source-linked literature report.
- `skills/literature-analysis/`: extract and compare methods from the verified
  source packet.
- `skills/literature-proof-framework/`: turn supported methods into candidate
  proof frameworks and explicit proof obligations.
- `skills/qskill/`: route a complete `search -> analysis -> framework -> report`
  run.

Read the relevant nested `SKILL.md` before each stage. Use `qskill` only when
the user asks for the complete pipeline.

## Workflow

1. Normalize the exact problem, graph class or mathematical setting,
   quantifiers, parameter range, and current claimed status.
2. Ask before starting network research when browsing was not already
   requested. Search primary sources first and record URLs and access dates.
3. Produce the literature report under a user-approved output root, defaulting
   to `outputs/literature_reports/`.
4. Analyze only papers whose text or adequate source evidence is available.
   Mark missing method details rather than reconstructing them from titles or
   abstracts.
5. Build candidate proof frameworks. Label every unsupported step as a proof
   obligation; never present a framework as a proof or a proposed variant as
   novel without verification.
6. Assemble Markdown and optional PDF output under `outputs/`. PDF conversion
   is best effort and requires local `pandoc` and XeLaTeX.

## Evidence Contract

- Separate `source states`, `inference`, `candidate direction`, and
  `verified result`.
- Verify citation title, authors, year, venue, and URL before treating a source
  as confirmed.
- Do not infer that a problem remains open from an old survey alone.
- Do not claim novelty, feasibility, or proof completion without the relevant
  literature check or mathematical verification.
- Preserve every intermediate JSON artifact so downstream stages can identify
  exactly what evidence they consumed.

## Outputs

The default package-relative output layout is:

```text
outputs/
├── outputs/literature_reports/
├── outputs/literature_analysis_reports/
├── outputs/literature_proof_reports/
└── outputs/qs_reports/
```

Never overwrite an existing report. Add a version suffix and keep generated
outputs out of git.

``````

### [skills/open-problem-research-pipeline/skills/literature-analysis/SKILL.md](https://github.com/VeryMath/AI4Math-Auto-Research/blob/76500ec5960738a521a0f94c00bb375bef20728f/skills/open-problem-research-pipeline/skills/literature-analysis/SKILL.md)

``````markdown
---
name: literature-analysis
description: 对 literature-search skill 输出的文献调研结果进行深度分析，提取各文献的证明方法、技术思想，按数学方法分类，输出结构化分析报告。
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# 文献方法分析技能

## 功能

输入来自 literature-search skill 的调研结果（JSON 或 MD），或用户手动输入的一组文献，本skill自动完成：
1. 逐篇分析每篇文献使用的**证明方法、技术路线、核心思想**
2. 从数学学术层面进行**方法分类**（如：组合方法、代数方法、概率方法、分析方法等）
3. 绘制**方法演化图谱**（各方法之间的继承、改进、交叉关系）
4. 输出结构化的文献方法分析报告

## 触发方式

### 方式一：链式调用（接在 literature-search 之后）
literature-search 输出保存到 `outputs/literature_reports/` 后，直接调用本skill分析该JSON文件。

### 方式二：触发词调用
用户输入 `skill2: <文献列表>` 即可手动调用。

## 工作流程

### Step 1：输入解析

#### 场景A：消费 literature-search 的 JSON 输出
- 读取 `outputs/literature_reports/<slug>_文献调研报告_<date>.json`
- 提取 `key_papers`、`known_results`、`timeline`、`summary` 等字段

#### 场景B：用户手动输入文献列表
- 用户通过 `skill2:` 后跟若干文献信息（标题、作者、摘要等）
- 解析文献列表，识别每篇文献的核心问题和目标

### Step 2：逐篇方法提取

对每篇文献，提取以下方法信息：

| 维度 | 描述 |
|------|------|
| **问题转化** | 原文如何将问题重新表述或简化 |
| **证明框架** | 整体论证结构（反证法、归纳法、构造法、概率方法等） |
| **核心技术** | 使用的具体数学工具（如：投影分析、SOS/SDP、Gröbner基、随机图论等） |
| **关键引理** | 证明中依赖的核心引理或已知结果 |
| **创新点** | 区别于前人工作的新思想 |
| **适用范围** | 该方法的适用范围和局限性 |

只从论文正文、补充材料或用户提供的可靠方法说明中提取证明方法。标题、摘要和二手
综述不足以支撑详细证明框架；证据不足的字段写为 `not-established`，不得按常识补全。
“创新点”必须区分论文作者的明确主张与本 skill 的比较性推断。

### Step 3：方法分类

将提取的方法按数学学术层面归类：

#### 一级分类（数学分支）
| 类别 | 说明 |
|------|------|
| **组合方法** | 图论、极值组合、投影分析、双计数等 |
| **代数方法** | SOS/SDP、多项式方法、Gröbner基、表示论等 |
| **分析方法** | 函数分析、不等式估计、渐近分析等 |
| **概率方法** | 随机图、概率不等式、Lovász局部引理等 |
| **计算方法** | 半定规划、数值验证、计算机辅助证明等 |

#### 二级分类（技术路线）
在每个一级分类下，按具体技术路线进一步细分。

### Step 4：方法演化图谱

构建各方法之间的演化关系：

```
[原始问题框架]
    ├── 继承/改进 → [方法A_v1] → [方法A_v2] → ...
    ├── 交叉融合 → [方法A+B]
    └── 全新范式 → [方法C]
```

### Step 5：输出报告

输出包含：

```json
{
  "source_problem": "原始问题描述",
  "source_report": "来源报告的路径（场景A）或 用户输入（场景B）",
  "method_classification": {
    "combinatorial": [
      {
        "method_name": "方法名称",
        "papers": ["使用该方法的论文列表"],
        "core_idea": "核心思想描述",
        "evolution": "该方法在时间线上的演变"
      }
    ],
    "algebraic": [...],
    "probabilistic": [...],
    "analytic": [...],
    "computational": [...]
  },
  "innovation_flow": [
    {
      "from": "方法/论文A",
      "to": "方法/论文B",
      "relation": "改进/融合/颠覆",
      "description": "关系描述"
    }
  ],
  "method_timeline": [
    {"year": "...", "method": "...", "paper": "...", "significance": "..."}
  ],
  "summary": "综合评述：主流方法、趋势、空白",
  "cross_references": ["各方法之间的交叉引用关系"]
}
```

### Step 6：保存结果（自动持久化）

每次调用本skill，输出产物必须自动保存到以下位置，**不允许跳过保存步骤**：

**主存路径**（固定）：`outputs/literature_analysis_reports/`

**备用路径**（当主存路径不可写时）：当前工作目录下的 `outputs/literature_analysis_reports/`

**文件命名格式**：
```
<问题英文缩写（CamelCase）>_方法分析报告_<YYYY-MM-DD>.md
<问题英文缩写（CamelCase）>_方法分析报告_<YYYY-MM-DD>.json
```

**保存前的准备工作**：
- 若 `outputs/literature_analysis_reports/` 目录不存在，先用 `mkdir -p` 创建
- JSON 文件必须是合法 JSON（可由其他 skill 直接消费）
- 如果同日期同名文件已存在，添加后缀 `_v2`、`_v3` 以避免覆盖

**输出产物清单**：
| 文件 | 用途 | 消费方 |
|------|------|--------|
| `*.md` | 人类可读的详细方法分析报告 | 直接反馈给用户 |
| `*.json` | 结构化数据（method_classification/innovation_flow等） | 嵌入其他skill / 后续程序化调用 |

## 嵌入其他Skill

其他Skill通过以下方式调用本skill：

1. 在Agent prompt中添加：
   ```
   如需对文献调研结果进行方法分析，请使用 literature-analysis skill。
   调用方式：
   - 链式调用：先执行literature-search，然后读取其JSON输出并传递给literature-analysis
   - 触发词：用户输入 "skill2: <文献信息>" 直接进入方法分析流程
   ```

2. 程序化调用：在 workflow 中组合两个skill：
   ```
   Step 1: 调用 literature-search（输出→outputs/literature_reports/*.json）
   Step 2: 读取该JSON，调用 literature-analysis（输出→outputs/literature_analysis_reports/*.json）
   ```

## 输出格式（Markdown报告）

```
# [问题名称] — 文献方法分析报告

## 1. 分析来源
[来源说明：来自literature-search报告 / 用户手动输入]

## 2. 方法分类总览

### 2.1 [方法大类一：如 组合方法]
- **方法名**: [描述]
  - 代表论文: ...
  - 核心思想: ...
  - 技术路线: ...

### 2.2 [方法大类二]
- ...

## 3. 逐篇方法分析

| 论文 | 方法类别 | 核心技术 | 创新点 | 局限性 |
|------|----------|----------|--------|--------|
| ...   | ...      | ...      | ...    | ...    |

## 4. 方法演化图谱

（文字描述或Mermaid流程图）

## 5. 跨方法关系

- [方法A] 为 [方法B] 提供了 [XX] 基础
- [方法C] 融合了 [方法A] 和 [方法D] 的思想
- ...

## 6. 综合评述

[方法趋势、主流方向、可能的突破点、空白区域]

## 7. 参考文献
```

``````

### [skills/open-problem-research-pipeline/skills/literature-proof-framework/SKILL.md](https://github.com/VeryMath/AI4Math-Auto-Research/blob/76500ec5960738a521a0f94c00bb375bef20728f/skills/open-problem-research-pipeline/skills/literature-proof-framework/SKILL.md)

``````markdown
---
name: literature-proof-framework
description: 基于 literature-analysis 输出的方法分析报告，为原始数学问题构建多个可行的证明框架/解决方案框架。
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# 数学证明框架构建技能

## 功能

输入来自 literature-analysis skill 输出的方法分析报告（JSON），本skill自动完成：
1. 解析原始大问题以及 skill2 中提取的各文献方法、技术、思想
2. 对每种方法评估其优势和局限性
3. 将不同方法组合、嫁接、改进，构建**多个可行的证明框架**
4. 每个框架必须满足：有明确的数学逻辑链条、基于现有成果有迹可循、具有可行性

本 skill 输出的是**候选证明框架**，不是证明。每一步都必须指向已核验结果、明确
假设或尚未闭合的 proof obligation。只要存在未闭合义务，状态必须保持
`candidate` 或 `partial`；不得写成“定理已证”。

## 核心原则

- **不直接尝试证明或解决原始问题**，只构建证明/解决方案的框架
- 框架可以有多个，不要求唯一
- 每个框架必须有明确的数学依据，不能凭空创造
- 框架之间可以相互独立，也可以互补
- 明确指出每个框架的优势、劣势、关键难点

## 触发方式

### 方式一：链式调用（接在 literature-analysis 之后）
先执行 skill1 → skill2，将 skill2 输出的 JSON 传递给本skill。

### 方式二：触发词调用
用户输入 `skill3: <来自 skill2 的报告信息>` 手动调用。

## 工作流程

### Step 1：输入解析

#### 场景A：链式输入（来自 literature-analysis）
- 读取 `outputs/literature_analysis_reports/<slug>_方法分析报告_<date>.json`
- 提取：`source_problem`（原始问题）、`method_classification`（方法分类）、`innovation_flow`（演化关系）、`method_timeline`（时间线）、`summary`（综合评述）

#### 场景B：用户手动输入
- 用户通过 `skill3:` 后提供方法分析信息
- 解析后提取同样的关键信息

### Step 2：方法可行性评估

对 skill2 中识别出的每种方法/技术路线，从以下维度进行评估：

| 维度 | 评估内容 |
|------|----------|
| **成熟度** | 该方法在文献中被验证的程度（如：仅在小规模验证/有完整理论/有数值实验） |
| **扩展潜力** | 该方法是否有被推广到一般情况的潜力 |
| **瓶颈** | 该方法当前遇到的核心障碍（如：SDP规模爆炸、组合分析精度极限） |
| **改进方向** | 基于文献中已有工作，可行的改进思路 |
| **组合可能性** | 该方法能否与其他方法融合 |

### Step 3：证明框架构建

基于评估结果，构建多个**候选证明框架**。每个框架必须包含：

```
框架名称：[名称]
核心思路：[一句话概括]
依赖的方法：[来自skill2的哪些方法]
逻辑链条：
  Step 1: ... → 依据：[引用现有结果]
  Step 2: ... → 依据：[引用现有结果]
  ...
关键难点：[这个框架中最难突破的点】
可行性判断：[高/中/低] — [理由]
预测可能结果：[如果能走通，能得到什么结论]
```

#### 常见框架类型

| 类型 | 说明 | 示例 |
|------|------|------|
| **改进型** | 在现有最佳方法上做增量改进 | Steiner加权策略进一步优化 |
| **融合型** | 将两种独立方法结合 | 组合直觉指导SOS构造 |
| **降维型** | 将原问题转化为更简单的问题 | Roman支配数转化思路 |
| **突破型** | 引入全新的方法范式 | 用代数拓扑方法替代组合分析 |
| **分治型** | 将原问题分解为若干子问题分别处理 | 按图类分情况处理 |

### Step 4：框架对比与推荐

将所有构建的框架进行对比：

| 框架 | 可行性 | 预期收益 | 所需工作量 | 风险 |
|------|--------|----------|------------|------|
| ...   | ...    | ...      | ...        | ...  |

给出推荐排序，并说明理由。

### Step 5：输出报告

```json
{
  "source_problem": "原始问题描述",
  "source_analysis": "来源方法分析报告的路径",
  "framework_methodology": "框架构建的方法论说明",
  "frameworks": [
    {
      "name": "框架名称",
      "type": "改进型/融合型/降维型/突破型/分治型",
      "core_idea": "核心思路",
      "depends_on": ["依赖的方法/文献"],
      "logic_chain": [
        {"step": 1, "action": "...", "evidence": "依据的现有结果"},
        {"step": 2, "action": "...", "evidence": "..."}
      ],
      "key_difficulty": "关键难点",
      "feasibility": "高/中/低",
      "feasibility_reason": "理由",
      "predicted_outcome": "如果能走通的预期结论",
      "strengths": ["优势1", "优势2"],
      "weaknesses": ["劣势1", "劣势2"]
    }
  ],
  "framework_comparison": [
    {"framework": "框架A", "feasibility": "...", "expected_gain": "...", "risk": "..."}
  ],
  "recommendation": "推荐排序和理由",
  "summary": "综合评述"
}
```

### Step 6：保存结果（自动持久化）

**主存路径**：`outputs/literature_proof_reports/`

**备用路径**：当前工作目录下的 `outputs/literature_proof_reports/`

**文件命名格式**：
```
<问题英文缩写（CamelCase）>_证明框架报告_<YYYY-MM-DD>.md
<问题英文缩写（CamelCase）>_证明框架报告_<YYYY-MM-DD>.json
```

## 嵌入其他Skill

在另一个skill的SKILL.md或agent prompt中加入：

```markdown
## 外部skill调用

当需要从已有方法分析构建证明框架时，使用 literature-proof-framework skill。

**链式调用流程**：
1. 调用 literature-search（skill1:）→ 文献调研
2. 调用 literature-analysis（skill2:）→ 方法分析
3. 调用 literature-proof-framework（skill3:）→ 证明框架构建

**输入**：outputs/literature_analysis_reports/*.json
**输出**：outputs/literature_proof_reports/*.json（含 frameworks 数组，每个框架有完整逻辑链条）

**消费方式**：读取输出JSON的 frameworks 字段，可作为后续实验设计或写作的输入。
```

## 输出格式（Markdown报告）

```
# [问题名称] — 证明框架报告

## 1. 分析来源
[来自 skill2 的报告路径]

## 2. 方法可行性评估

### 2.1 [方法A]
- 成熟度: ...
- 扩展潜力: ...
- 瓶颈: ...
- 改进方向: ...

### 2.2 [方法B]
- ...

## 3. 证明框架

### 框架一：[名称]（[类型]）
**核心思路**: ...
**依赖的方法**: ...
**逻辑链条**:
  Step 1: ...（依据: ...）
  Step 2: ...（依据: ...）
  ...
**关键难点**: ...
**可行性**: ...

### 框架二：[名称]（[类型]）
...

## 4. 框架对比

| 框架 | 可行性 | 预期收益 | 风险 |
|------|--------|----------|------|
| ...  | ...    | ...      | ...  |

## 5. 推荐
[推荐顺序和理由]

## 6. 参考文献
```

``````

### [skills/open-problem-research-pipeline/skills/literature-search/SKILL.md](https://github.com/VeryMath/AI4Math-Auto-Research/blob/76500ec5960738a521a0f94c00bb375bef20728f/skills/open-problem-research-pipeline/skills/literature-search/SKILL.md)

``````markdown
---
name: literature-search
description: 根据用户提出的数学公开问题/猜想，查阅相关文献，整理当前研究进展、已有结果、主要方法，输出详细调研报告。
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# 数学问题文献调研技能

## 功能

用户输入一个数学公开问题（猜想、未解决问题等），本skill自动完成：
1. 分析问题，识别核心数学概念、关键词、相关领域
2. 联网搜索该问题的研究现状、最新进展、已有结果
3. 整理输出结构化的文献调研报告

## 触发方式

### 方式一：标准Skill调用
在opencode.json中配置后，通过匹配描述自动触发。

### 方式二：触发词调用（推荐）
用户输入 `skill1: <数学问题描述>` 即可调用。

## 工作流程

### Step 0：问题精确化确认（新增）

**目标**：确保输入的数学问题被精确识别，避免因用户表述笼统导致分析偏差。

**流程**：
1. 对用户输入的问题描述进行**快速联网搜索**，查找最匹配的已知数学问题（猜想、定理、公开问题等）
2. 将搜索到的最接近的问题的**精确表述**呈现给用户，并询问："您要问的是这个问题吗？"
3. 用户确认后，进入 Step 1
4. 如果用户否认，要求用户提供更完整的问题信息，返回 Step 0

**注意**：如果用户输入的问题本身就非常明确（如 "Vizing猜想"、"黎曼猜想"），则跳过询问，直接进入 Step 1。

### Step 1：问题分析
- 提取问题中的核心数学对象、术语、已知条件
- 判断所属数学分支（数论/代数/几何/分析/拓扑/组合/概率/优化等）
- 生成初始搜索关键词（含中英文、同义词、缩写）

### Step 2：联网搜索
使用WebFetch工具搜索以下来源：
- **arXiv**：搜索相关预印本 (`https://arxiv.org/search/?query=...&searchtype=all`)
- **Wikipedia / MathWorld**：获取问题背景和已知结果
- **Google Scholar / Semantic Scholar**（可选）：搜索高质量引用
- **MathSciNet / zbMATH**（可选）：搜索经典文献

**来源核验要求**：

- 优先论文原文、作者主页、期刊/会议页面、arXiv 和权威数据库；
- 每条确认结果记录标题、作者、年份、URL 与访问日期；
- Wikipedia、MathWorld 和搜索摘要只作为线索，不能单独支撑“已解决”“仍开放”或最新进展；
- 无法访问论文全文时，明确区分“摘要声明”与“已检查正文”；
- 当前状态具有时效性，输出前必须重新核验；无法联网时标记 `unverified`。

### Step 3：信息整理
对搜索结果进行结构化提取：
- 问题起源与背景
- 目前已知的部分结果（特殊情况、边界条件、下界/上界等）
- 主要研究方向和流派
- 关键论文与主要贡献者
- 未解决的核心难点

### Step 4：输出报告
输出包含：

```json
{
  "problem": "问题原始描述",
  "domain": "所属数学分支",
  "status": "open/partially_solved/solved",
  "known_results": [
    {
      "result": "已知结果描述",
      "author": "作者",
      "year": "年份",
      "source": "arXiv/期刊等",
      "significance": "重要性说明"
    }
  ],
  "timeline": [
    {"year": "年份", "event": "重要进展"}
  ],
  "key_papers": [
    {"title": "标题", "author": "作者", "arxiv_id": "编号", "url": "链接"}
  ],
  "open_difficulties": ["难点1", "难点2"],
  "summary": "综合评述（1-2段）",
  "references": [
    {"title": "...", "authors": "...", "venue": "...", "url": "..."}
  ]
}
```

### Step 5：保存结果（自动持久化）

每次调用本skill，输出产物必须自动保存到以下位置，**不允许跳过保存步骤**：

**主存路径**（固定）：`outputs/literature_reports/`

**备用路径**（当主存路径不可写时）：当前工作目录下的 `outputs/literature_reports/`

**文件命名格式**：
```
<问题英文缩写（CamelCase）>_文献调研报告_<YYYY-MM-DD>.md
<问题英文缩写（CamelCase）>_文献调研报告_<YYYY-MM-DD>.json
```

**保存前的准备工作**：
- 若 `outputs/literature_reports/` 目录不存在，先用 `mkdir -p` 创建
- JSON 文件必须是合法 JSON（可由其他 skill 直接 `import`/`json.load` 消费）
- 如果同日期同名文件已存在，添加后缀 `_v2`、`_v3` 以避免覆盖

**输出产物清单**：
| 文件 | 用途 | 消费方 |
|------|------|--------|
| `*.md` | 人类可读的详细报告 | 直接反馈给用户 |
| `*.json` | 结构化数据（known_results/timeline/key_papers等） | 嵌入其他skill / 后续程序化调用 |

## 嵌入其他Skill

其他Skill通过以下方式调用本skill：

1. 在opencode.json中配置triggers，或在prompt中引用本skill描述
2. 在Agent prompt中添加：
   ```
   如需查阅数学问题的文献资料，请使用 literature-search skill。
   调用方式：以 "skill1:" 开头后接数学问题描述。
   ```
3. 程序化调用：在opencode.json中为当前skill配置 `{"command": "skill1:", "skill": "literature-search"}`

## 输出格式（Markdown报告）

```
# [问题名称] — 文献调研报告

## 1. 问题概述
[问题的数学描述和背景]

## 2. 当前状态
[open / partially_solved / solved]

## 3. 已知结果

### 3.1 [子方向一]
- **[作者, 年份]**: [结果描述]

### 3.2 [子方向二]
- ...

## 4. 研究时间线

| 年份 | 事件 | 贡献者 |
|------|------|--------|
| ...  | ...  | ...    |

## 5. 关键文献

| # | 标题 | 作者 | 年份 | 来源 | 链接 |
|---|------|------|------|------|------|
| 1 | ...  | ...  | ...  | ...  | ...  |

## 6. 未解决难点
- ...

## 7. 综合评述
[整体判断、未来方向]

## 8. 参考文献
[完整列表]
```

``````

### [skills/open-problem-research-pipeline/skills/qskill/SKILL.md](https://github.com/VeryMath/AI4Math-Auto-Research/blob/76500ec5960738a521a0f94c00bb375bef20728f/skills/open-problem-research-pipeline/skills/qskill/SKILL.md)

``````markdown
---
name: qskill
description: 最终的组合大skill。对用户输入的数学公开问题，依次调用 literature-search、literature-analysis、literature-proof-framework，输出完整的文献调研—方法分析—证明框架三合一报告。
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# QSkill — 完整问题分析管线

## 功能

对用户输入的**一个或多个数学公开问题**，自动依次调用三个子skill：
1. **literature-search**（skill1）— 文献调研：搜索问题研究现状
2. **literature-analysis**（skill2）— 方法分析：提取各文献的方法、技术、思想
3. **literature-proof-framework**（skill3）— 证明框架构建：基于现有方法构建多个可行的证明方案

最终输出一个**完整的三合一报告**（PDF），包含上述所有子skill的输出，并保存到 `outputs/qs_reports/` 下。

## 状态边界

- 文献事实必须带可核验来源；旧资料不能单独证明问题的当前状态。
- 方法分析只覆盖已读取的证据，不能从标题或摘要重建证明细节。
- 证明框架属于候选路线；未闭合 proof obligations 时不得声称得到证明。
- “新问题”“新方法”和“可行”均为待核验标签，除非已完成对应检索或验证。

## 触发方式

用户输入 `qskill: <数学问题描述>` 即可调用。

### 多问题处理

如果用户输入多个问题，需明确说明（如"两个问题"、"问题1：... 问题2：..."），对每个问题**独立执行**完整的 skill1→skill2→skill3 管线。

## 工作流程

### Phase 0：输入解析

- 判断用户输入是**单个问题**还是**多个问题**
- 如果是多个问题，分割为独立的问题列表
- 对每个问题，生成唯一 slug（英文缩写，CamelCase）

### Phase 1：调用 skill1 — 文献调研

对每个问题：

1. **问题精确化确认**（skill1 Step 0）：
   - 快速联网搜索最匹配的已知数学问题
   - 如果问题不明确，向用户展示精确表述并确认
   - 如果问题已明确，直接继续

2. 执行 skill1 完整流程（Step 1-5）：
   - 分析问题 → 联网搜索 → 信息整理 → 输出报告
   - 保存到 `outputs/literature_reports/<slug>_文献调研报告_<date>.json`

3. 将 skill1 的 JSON 输出摘要嵌入最终报告

### Phase 2：调用 skill2 — 方法分析

对每个问题：

1. 读取 skill1 输出的 `<slug>_文献调研报告_<date>.json`
2. 执行 skill2 完整流程（Step 1-6）：
   - 提取方法 → 方法分类 → 演化图谱 → 输出报告
   - 保存到 `outputs/literature_analysis_reports/<slug>_方法分析报告_<date>.json`

3. 将 skill2 的 JSON 输出摘要嵌入最终报告

### Phase 3：调用 skill3 — 证明框架构建

对每个问题：

1. 读取 skill2 输出的 `<slug>_方法分析报告_<date>.json`
2. 执行 skill3 完整流程（Step 1-6）：
   - 方法评估 → 框架构建 → 对比推荐 → 输出报告
   - 保存到 `outputs/literature_proof_reports/<slug>_证明框架报告_<date>.json`

3. 将 skill3 的 JSON 输出摘要嵌入最终报告

### Phase 4：组装最终报告

对每个问题，将 Phases 1-3 的输出汇总为一个章节。

#### 单问题报告结构

```
# [问题名称] — 完整分析报告

## 第一章：文献调研（来自 literature-search）
- 问题概述
- 当前状态
- 已知结果
- 关键文献
- 综合评述

## 第二章：方法分析（来自 literature-analysis）
- 方法分类总览
- 逐篇方法分析
- 方法演化图谱
- 跨方法关系

## 第三章：证明框架（来自 literature-proof-framework）
- 方法可行性评估
- 证明框架列表（每个含逻辑链条）
- 框架对比与推荐
```

#### 多问题报告结构

```
# 多问题完整分析报告

## 问题一：[名称]
  [章节1-3同上]

## 问题二：[名称]
  [章节1-3同上]
```

### Phase 5：输出 PDF 并保存

1. 先将 Markdown 报告保存到 `outputs/qs_reports/`，再运行 `python3 <package-root>/skills/qskill/md2pdf.py <md文件路径> outputs/qs_reports` 生成 PDF。
2. 该脚本需要系统安装 Pandoc 和 XeLaTeX，并使用 `--pdf-engine=xelatex` 编译。
3. 需要指定中文字体时，设置 `AI4MATH_CJK_FONT`，或在命令末尾添加 `--cjk-font "<已安装的中文字体名称>"`。
4. 缺少 Pandoc、XeLaTeX，或 PDF 生成失败时，保留 Markdown 源文件，并报告命令的非零退出状态与错误信息。

**文件命名**：
```
<问题英文缩写（CamelCase）>_完整分析报告_<YYYY-MM-DD>.pdf    （单问题）
MultiProblem_完整分析报告_<YYYY-MM-DD>.pdf                   （多问题）
```

同时保存对应的 Markdown 源文件：
```
<问题英文缩写（CamelCase）>_完整分析报告_<YYYY-MM-DD>.md
```

### 输出产物清单

| 文件 | 用途 |
|------|------|
| `outputs/qs_reports/<slug>_完整分析报告_<YYYY-MM-DD>.md` | Markdown 源文件（可嵌入其他skill） |
| `outputs/qs_reports/<slug>_完整分析报告_<YYYY-MM-DD>.pdf` | PDF 文档（直接阅读） |
| `outputs/literature_reports/<slug>_文献调研报告_<YYYY-MM-DD>.json` | skill1 中间产物 |
| `outputs/literature_analysis_reports/<slug>_方法分析报告_<YYYY-MM-DD>.json` | skill2 中间产物 |
| `outputs/literature_proof_reports/<slug>_证明框架报告_<YYYY-MM-DD>.json` | skill3 中间产物 |

## skill1 的"问题精确化确认"说明

在调用 skill1 的 Step 0 时，需注意：
- 如果用户输入的问题本身就是精确的数学猜想名（如 "P vs NP"、"孪生素数猜想"、"Vizing猜想"），**直接跳过确认步骤**
- 如果用户输入描述模糊（如 "那个关于素数的猜想"、"图论中乘积的问题"），则需要联网搜索找出最匹配的问题，展示给用户确认
- 确认过程只做**一次**，如果用户否认则要求输入更精确的描述

## 嵌入其他Skill

由于 qskill 本身就是顶层 skill，其他更大的 skill 可以直接：

1. 在 prompt 中引用：
   ```
   如需对数学公开问题进行完整分析（文献调研+方法分析+证明框架），使用 qskill。
   触发词：qskill: <问题描述>
   输出：outputs/qs_reports/<slug>_完整分析报告_<date>.json（含三阶段的全部数据）
   ```

2. 读取 `outputs/qs_reports/*.json` 中的 `literature_review`、`method_analysis`、`proof_frameworks` 三字段分别获取各阶段结果。

## MWE

用户输入：
```
qskill: Vizing猜想
```

输出过程：
1. skill1 Step 0：问题已明确，跳过确认
2. skill1：搜索文献 → 保存到 `outputs/literature_reports/VizingConjecture_文献调研报告_2026-07-10.json`
3. skill2：方法分析 → 保存到 `outputs/literature_analysis_reports/VizingConjecture_方法分析报告_2026-07-10.json`
4. skill3：构建框架 → 保存到 `outputs/literature_proof_reports/VizingConjecture_证明框架报告_2026-07-10.json`
5. 组装报告 → 保存到 `outputs/qs_reports/VizingConjecture_完整分析报告_2026-07-10.pdf`

``````

### [skills/proof-blueprint-review/SKILL.md](https://github.com/VeryMath/AI4Math-Auto-Research/blob/76500ec5960738a521a0f94c00bb375bef20728f/skills/proof-blueprint-review/SKILL.md)

``````markdown
---
name: proof-blueprint-review
description: "Use when Codex should work as a coding-agent-native proof planning and review workflow: transform a candidate theorem, proof sketch, problem artifact, or proof_obligations into a proof blueprint, verifier-style report, repair hints, proof-obligation ledger patches, and a strict proof acceptance decision without treating API access as the default path."
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Proof Blueprint Review

This file is the shared Skill layer for the proof blueprint review package.
Keep platform adapters thin and route durable proof behavior back here and to
the `references/` protocol files.

## Core Stance

Act as a coding-agent coordinator for agent-mediated proof generation and
verification. The agent reads the problem, writes a proof blueprint, performs or
coordinates a verifier-style review, converts failures into repair hints and
proof obligations, and reports proof status with strict evidence.

This is not an API wrapper. External verifier services or model APIs
may be used when available and explicitly appropriate, but the primary workflow
is agent-mediated and artifact-first.

Reply to the user in Simplified Chinese by default. Keep commands, file paths,
JSON keys, theorem labels, verifier fields, and artifact names in English.

## First Move

Start from the user's candidate theorem, proof sketch, proof obligations, or
problem artifact. If the statement is ambiguous, ask one focused mathematical
question. Otherwise write or update the proof-state artifacts and continue.

Use this visible loop:

1. Normalize the problem statement and allowed assumptions.
2. Convert known obligations into a proof blueprint plan.
3. Draft or revise `proof_blueprint.md`.
4. Run a verifier-style review with explicit verdict fields.
5. Convert gaps, critical errors, and weak citations into `repair_hints` and
   `proof_obligation_patches`.
6. Iterate only on clear repair targets.
7. Apply the proof acceptance gate before reporting any proof as accepted.

## Role Separation

Keep generation and verification roles separate in artifacts:

- Generation role: explores proof routes, decomposes goals, records dependencies,
  and drafts `proof_blueprint.md`.
- Verification role: checks the complete proof blueprint, reports gaps and
  critical errors, and issues a verdict.

Do not let a generated blueprint approve itself.

## Artifact Contract

Write durable artifacts whenever proof work is substantive:

- `problem_intake.md`
- `proof_blueprint.md`
- `generation_trace.json`
- `verification_report.json`
- `verification_summary.md`
- `repair_hints.md`
- `proof_obligation_patches.json`
- `acceptance_gate.md`

For the agent-mediated contract, read
`references/agent-mediated-proof-protocol.md`.

## Proof Acceptance

Never present a proof as accepted merely because a blueprint is plausible.
Accept a proof only when:

- the theorem statement matches the user's intended statement;
- all assumptions and black boxes are explicit and allowed;
- the verification evidence has `verdict="correct"` or an equivalent accepted
  human/verifier gate;
- there are no unresolved `critical_errors`;
- there are no unresolved `gaps`.

If any condition is missing, report the state as `exploratory`, `partial`,
`blocked`, or `unverified`.

Distinguish proof-status layers:

- `accepted_by_review`: verifier-style or human review accepts the blueprint
  under stated assumptions.
- `externally_verified`: an external prover/verifier service accepted the proof
  and its evidence is recorded.
- `machine_checked`: a proof assistant such as Lean checked the final proof.

Do not call `accepted_by_review` a verified proof.

## Reference Routing

- For related public references, read the root README.
- For the full agent-mediated workflow, read
  `references/agent-mediated-proof-protocol.md`.
- For proof blueprint generation, read `references/generation-agent.md`.
- For verifier-style review, read `references/verification-agent.md`.
- For final proof status, read `references/proof-acceptance-contract.md`.

## Human Intervention

Ask the user before:

- changing the theorem statement or hypotheses;
- accepting a cited theorem as a black box;
- discarding a proof route the user prefers;
- claiming a proof has passed a human/verifier gate;
- launching an external verifier or API-backed run.

## Failure Modes

- If the proof fails locally, preserve the failed route and write repair hints.
- If a gap changes the intended theorem, ask the user before weakening or
  strengthening the statement.
- If verification evidence is unavailable, continue only as an exploratory proof
  session and label all drafts unverified.
- If feedback is vague, convert it into explicit proof obligations before
  attempting another proof draft.

``````

### [skills/rethlas-helper/SKILL.md](https://github.com/VeryMath/AI4Math-Auto-Research/blob/76500ec5960738a521a0f94c00bb375bef20728f/skills/rethlas-helper/SKILL.md)

``````markdown
---
name: rethlas-helper
description: Install and configure Rethlas for OpenCode, remember its user-level installation path, locate it from any OpenCode Desktop project or conversation, and run natural-language mathematics proof generation and verification. Use whenever the user asks to install or configure Rethlas, solve a mathematics problem with Rethlas, continue a Rethlas run, inspect Rethlas results, or repair a Rethlas setup. 用于在 OpenCode 中安装和配置 Rethlas、记住本机安装路径、从任意项目或新对话定位 Rethlas，以及运行自然语言数学证明的生成、验证和修复流程。
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Rethlas Helper for OpenCode

Use this skill as the global OpenCode entry point for Rethlas. Resolve the
remembered installation before every task, then route the request to setup,
proof generation, continuation, or result inspection.

## Select language and scope

Use the `.en.md` reference for English requests and the `.zh-CN.md` reference
for Chinese requests. Read both versions for bilingual or translation work.
Load the reference for the current phase together with its named prerequisites.

## Resolve the installation first

Set `SKILL_DIR` to the base directory reported when OpenCode loads this skill.
Inspect the user-level installation record:

```bash
python3 "$SKILL_DIR/scripts/rethlas_helper.py" installation-show --json
```

Interpret the result:

- `configured: true` and `valid: true`: set `TARGET` to `rethlas_home` and
  continue without asking the user for a repository path.
- an `error` field: report the configuration problem and ask for the intended
  Rethlas location before updating the record.
- `configured: false`: enter the install flow and ask where Rethlas should be
  installed when the user has not supplied a destination.
- `configured: true` and `valid: false`: report the recorded path and error,
  then ask for the moved installation or a new destination.

OpenCode may request `external_directory` approval when `TARGET` is outside the
active project. Explain that the saved Rethlas installation is being accessed
and let the user approve the trusted directory. Keep the permission scope on
the exact Rethlas directory.

## Route the request

- **Install or repair:** follow all setup phases in order.
- **Solve a mathematics problem:** resolve `TARGET`, read the usage reference,
  and start the OpenCode generation and verification workflow.
- **Continue a run:** resolve `TARGET`, inspect the active runner and matching
  logs, memory, and results. Monitor an active process; after a completed run,
  report its state and ask before starting another model-backed run.
- **Inspect results:** resolve `TARGET` and report the exact blueprint, verified
  blueprint, logs, and verification state.
- **Check or change the saved path:** use `installation-show` or
  `installation-set` directly.

## Phase 1 — Install, locate, and remember Rethlas

Read:

- English: [install-clone.en.md](references/install-clone.en.md)
- 中文：[install-clone.zh-CN.md](references/install-clone.zh-CN.md)

Locate a recognized Rethlas repository or clone the upstream requested by the
user. After the repository root is recognized, remember its absolute path:

```bash
python3 "$SKILL_DIR/scripts/rethlas_helper.py" installation-set "$TARGET" --json
```

The command writes `rethlas_home` to the user-level OpenCode configuration
file shown in its output. Treat that file as local machine configuration.

## Phase 2 — Configure the OpenCode environment

Read:

- English: [environment.en.md](references/environment.en.md)
- 中文：[environment.zh-CN.md](references/environment.zh-CN.md)

Prepare the two Python environments, confirm the OpenCode CLI and the user's
existing provider connection, and inspect optional reference and website tools.
Let the user select the provider and model. Ask before network installation,
provider login, or a model-backed run.

## Phase 3 — Install the OpenCode compatibility files

Read:

- English: [opencode-patch.en.md](references/opencode-patch.en.md)
- 中文：[opencode-patch.zh-CN.md](references/opencode-patch.zh-CN.md)

Inspect patch applicability and the repository worktree. Apply the compatibility
patch after the user approves the repository edit and branch. Keep provider,
model, and credentials in the user's OpenCode configuration.

After setup, run the doctor without a target to confirm that the remembered
installation resolves from any working directory:

```bash
python3 "$SKILL_DIR/scripts/rethlas_helper.py" doctor --json
```

## Phase 4 — Solve problems and guide usage

Read:

- English: [usage.en.md](references/usage.en.md)
- 中文：[usage.zh-CN.md](references/usage.zh-CN.md)

For a plain-language problem request:

1. Resolve the remembered `TARGET`.
2. Save the mathematical problem as Markdown under
   `agents/generation/data/` using a clear problem identifier.
3. Place user-provided references in the matching `.refs/` directory.
4. Start the OpenCode verification service on port 8091.
5. Run the OpenCode generation runner with the selected problem file.
6. Follow iteration logs and report the final blueprint, verification verdict,
   and exact result paths in the current OpenCode Desktop conversation.

Ask once before the first model-backed operation in the task and state the
selected provider/model. Continue monitoring from the same conversation while
the run is active.

## Shared rules

- Install this skill globally when it should work across OpenCode projects:
  `~/.config/opencode/skills/rethlas-helper/`.
- Use the remembered path for new projects and new conversations.
- Preserve unrelated tracked and untracked files in the Rethlas repository.
- Keep credentials in user-level OpenCode storage.
- Retain logs and exact paths when reporting failures.
- Ask before staging, committing, pushing, network installation, provider
  login, or a model-backed run.

Bundled resources:

- `scripts/rethlas_helper.py`: installation path, doctor, patch status,
  installation, and removal commands.
- `assets/rethlas-opencode-compat.patch`: OpenCode compatibility files.

``````

## Computational-Mathematics

MIT License

Copyright (c) 2026 VeryMath

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.


### [SKILL.md](https://github.com/VeryMath/AI4Math-Computational-Mathematics/blob/3dd9b6b9c4eaf19cd92e0c025a4427b0fbe99256/SKILL.md)

``````markdown
---
name: ai4math-computational-mathematics
description: Route AI4Math computational mathematics tasks to the appropriate bundled skill package.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# AI4Math Computational Mathematics

Use this repository as a routing layer for computational mathematics workflows.

## Packages

- `skills/invariant-computation/`: route, compute, and validate algebraic,
  topological, geometric, TDA, and certified numerical invariants. Read its
  `SKILL.md`, README, and references before use.
- `skills/least-squares/`: least-squares regression, curve fitting, and
  parameter estimation. Read its `SKILL.md`, `README.md`, and examples before
  use.
- `skills/scientific-computing-reproduction/`: computational mathematics
  research-code reproduction, runtime planning, failure diagnosis, tuning,
  visualization, and evidence-backed reporting. Read its `SKILL.md`, README,
  and nested `skills/registry.yaml` before use.

Prefer package-local instructions over this router when running a concrete
workflow.

``````

### [skills/invariant-computation/SKILL.md](https://github.com/VeryMath/AI4Math-Computational-Mathematics/blob/3dd9b6b9c4eaf19cd92e0c025a4427b0fbe99256/skills/invariant-computation/SKILL.md)

``````markdown
---
name: invariant-computation
description: Use when a coding agent must compute, route, validate, or explain topological, geometric, or algebraic invariants such as homology, cohomology, Betti numbers, torsion, Euler characteristic, persistent homology, knot or manifold invariants, group homology, Hilbert series, Hilbert polynomials, Betti tables, dimensions, degrees, primary decompositions, or related invariants from mathematical objects, code, data, or papers.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Invariant Computation Skill

This Skill is an **Invariant Computation Routing & Verification** workflow for AI4Math tasks.

It helps a coding agent turn a mathematical object into a reviewed computational representation, choose an exact, symbolic, TDA, low-dimensional topology, group-homological, or certified numerical route, run only after approval, and report invariant evidence without overstating classification claims.

## Operating Principle

Keep six layers separate and reviewable:

1. **Source object:** what the user, paper, data file, code, or formula actually provides.
2. **Representation:** complex, chain complex, filtration, triangulation, knot diagram, group presentation, polynomial ideal, module, cone, or numerical system.
3. **Invariant target:** the exact invariant, coefficient ring or field, grading, orientation, filtration convention, and expected output form.
4. **Backend route:** tools and commands that can compute the invariant in the current environment.
5. **Validation checks:** structural checks, independent identities, small examples, or cross-tool comparisons.
6. **Evidence report:** logs, versions, artifacts, assumptions, failures, and limits.

Never let a backend's output outrun the reviewed representation and validation layer.

## Input Modes

Accept these inputs and route them through the same checkpoint:

- finite simplicial, cubical, Delta, CW, or chain complexes;
- point clouds, distance matrices, scalar fields, images, volumes, and explicit filtrations;
- manifold triangulations, ideal triangulations, census names, Dehn fillings, knots, links, braid words, PD codes, DT codes, or Gauss codes;
- finite groups, group presentations, permutation groups, polycyclic groups, and cellular group actions;
- polynomial rings, ideals, modules, quotient rings, schemes, varieties, sheaves, cones, monoids, and toric data;
- paper excerpts, LaTeX definitions, code, README instructions, or mixed mathematical bundles.

When the input is not already structured, write a `representation_checkpoint.md` before proposing executable commands.

## Reference Navigation

Start with `references/INDEX.md` for route selection.

Read only the references needed for the current task:

- `references/method_route_map.md`: read when classifying the mathematical object and invariant route.
- `references/tool_catalog.md`: read when choosing candidate tools and commands.
- `references/validation_checks.md`: read before accepting computed results.
- `references/failure_modes.md`: read when a computation fails, stalls, or returns suspicious evidence.
- `references/source_notes.md`: read when source attribution or official tool scope matters.

## Workflow

1. Identify the source object and requested invariant.
2. Ask for missing essentials only when they block representation: coefficient ring or field, dimension, orientation convention, grading, filtration direction, variable order, base field, or desired precision.
3. Build a representation checkpoint:

```text
source evidence:
object family:
representation:
target invariant:
coefficient ring or field:
conventions:
candidate exact routes:
candidate symbolic routes:
candidate certified numerical routes:
missing assumptions:
risks:
```

4. Choose a route using `references/method_route_map.md` and `references/tool_catalog.md`.
5. Write a bounded computation plan with exact commands, dependencies, expected outputs, timeout, and validation checks.
6. Ask before installing packages, changing environments, running long computations, editing source files, using remote APIs, or accepting final mathematical claims.
7. Run approved commands or draft backend-specific code only when appropriate.
8. Parse evidence into:

```text
outputs/<run_id>/
├── input_summary.md
├── representation_checkpoint.md
├── route_plan.md
├── commands/
├── logs/
├── results/invariant_summary.json
├── validation_report.md
└── RUN_SUMMARY.md
```

The JSON summary should validate against the
[versioned schema](schema/invariant_summary.schema.json). Use the
[known-answer example](examples/invariant_summary.example.json) as a shape
reference, not as evidence for a new computation.

9. Validate results using `references/validation_checks.md`.
10. Report the invariant, assumptions, checks passed, checks failed, software versions, and what the invariant does not prove.

## Route Families

- **Finite complexes:** use boundary matrices, Smith normal form, sparse field reductions, cochains, and Euler checks for homology, cohomology, Betti numbers, torsion, and cup products.
- **Persistent homology and TDA:** use filtered complexes, persistent cohomology, Rips/Cech/alpha/witness/cubical/lower-star routes, and diagram comparisons.
- **Low-dimensional topology and knot theory:** use triangulation, normal-surface, hyperbolic, and knot/link-diagram routes for homology, fundamental groups, knot groups, Alexander polynomials, Jones polynomials, HOMFLY-PT polynomials, determinants, signatures, linking numbers, volumes, and certified hyperbolic quantities.
- **Group and CW homological algebra:** use resolutions, chain complexes, group presentations, cellular actions, and abelianization checks for group homology and cohomology.
- **Algebraic geometry and commutative algebra:** use Groebner bases, syzygies, free resolutions, Hilbert series, primary decomposition, saturation, radicals, and sheaf or module methods.
- **Toric, polyhedral, and semigroup routes:** use cone, monoid, Hilbert basis, lattice-point, and toric ideal computations.
- **Numerical algebraic geometry:** use homotopy continuation, witness sets, monodromy, and interval or Krawczyk certification when exact symbolic routes are infeasible.

## Approval Rules

Ask before:

- installing GUDHI, SageMath, GAP/HAP, SnapPy, Regina, Macaulay2, Singular, OSCAR, polymake, Normaliz, or other mathematical systems;
- running expensive enumeration, Groebner basis, homotopy continuation, normal-surface, persistent-homology, or triangulation searches;
- changing source files, generated data, or computational environments;
- using remote services or API calls;
- stating final mathematical conclusions beyond the evidence.

Read-only inspection, local file parsing, and drafting route plans do not require approval unless the user has imposed stricter constraints.

## Validation

Use structural checks before trusting results:

- check simplicial closure, cubical dimensions, cell incidences, and `d_{n-1} d_n = 0`;
- verify filtration values are monotone on faces;
- record coefficient rings, fields, torsion visibility, and characteristic;
- compare Euler characteristic with alternating Betti sums;
- compare `H_1` with abelianization when a fundamental group or group presentation is available;
- use Poincare duality only when manifold hypotheses are verified;
- compare known examples such as spheres, tori, projective planes, lens spaces, the unknot, trefoil, figure-eight knot, Hopf link, cyclic groups, and standard ideals;
- cross-check with an independent backend for publication-grade claims when feasible;
- require certificates or interval-backed methods for floating hyperbolic or numerical algebraic geometry claims when available.

## Failure Modes

Call out these signals explicitly:

- representation is underspecified or not closed under faces;
- coefficient ring or characteristic changes the invariant;
- boundary maps do not compose to zero;
- filtrations have nonmonotone values or unstable tie-breaking;
- combinatorial explosion makes a naive route infeasible;
- Groebner, Smith normal form, or primary decomposition suffers coefficient swell;
- triangulation is nonmanifold, unsimplified, or convention-dependent;
- knot/link orientation, mirror, framing, normalization, reduced versus unreduced polynomial, or encoding conventions are unclear;
- numerical geometry is uncertified, ill-conditioned, or precision-sensitive;
- computed invariants are too weak to classify the object.

## Output Contract

Every final report should include:

- object representation and source evidence;
- invariant requested and invariant computed;
- coefficient ring or field and conventions;
- backend route and version evidence;
- exact command or code path used;
- a non-null invariant value unless the computation failed;
- validation checks and their results;
- unresolved ambiguity and next repair route;
- either a classification caveat or explicit theorem evidence supporting its omission.

``````

### [skills/least-squares/SKILL.md](https://github.com/VeryMath/AI4Math-Computational-Mathematics/blob/3dd9b6b9c4eaf19cd92e0c025a4427b0fbe99256/skills/least-squares/SKILL.md)

``````markdown
---
name: least-squares
description: >-
  Fits linear, polynomial, and nonlinear models to data using least squares
  regression. Supports ordinary least squares (OLS), weighted least squares
  (WLS), Ridge/Lasso regularization, custom nonlinear curve fitting, constrained
  least squares, MCMC Bayesian fitting, and statistical inference via numpy,
  scipy, scikit-learn, statsmodels, lmfit, cvxpy, iminuit, nlopt, jaxopt,
  and emcee. When no local library is available, searches GitHub for
  open-source fitting code. Uses for regression, trend analysis, curve fitting,
  and parameter estimation.
metadata:
  author: "李爽夕"
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

<!--
  作者：李爽夕
  数据来源：部分 benchmark 示例数据来自 NIST Statistical Reference Datasets (StRD)
  https://itl.nist.gov/div898/strd/nls/nls_main.shtml
  NIST 数据为美国政府公共领域产品，可自由使用，需注明来源。
-->

# 最小二乘拟合：数据建模与参数估计

## 适用场景

- **线性回归**：建立变量间的线性关系，如 `y = a + bx` 拟合销售趋势
- **多项式拟合**：拟合非线性但光滑的关系，如 `y = a + bx + cx^2` 拟合生长曲线
- **自定义模型拟合**：使用已知函数形式拟合，如指数衰减 `y = a*exp(-bx) + c`
- **加权拟合**：处理不同精度的数据点，如方差已知的测量数据
- **正则化回归**：防止过拟合，处理多重共线性，如 Ridge/Lasso 回归
- **带约束拟合**：参数有物理上下限或等式约束，如浓度必须为正
- **贝叶斯拟合**：需要参数后验分布，如 MCMC 采样

**输入**：可以是 **(x, y) 数据点**，也可以是 **已构建设计矩阵的 X, y**。

## Quick Start（先做这个）

按下面清单执行并在回答中保留结构。**环境准备必须先于拟合**。

- [ ] **环境准备与依赖安装（必须第一步）**：
  1. 检测 Python 环境中已安装的科学计算包：`pip list | findstr -i "numpy scipy scikit-learn statsmodels lmfit matplotlib cvxpy iminuit nlopt jax emcee"` 或 `pip list | grep -iE "numpy|scipy|scikit-learn|statsmodels|lmfit|matplotlib|cvxpy|iminuit|nlopt|jax|emcee"`
  2. 按需列出可用/缺失包，**询问用户**是否安装缺失的包
  3. 用户确认后执行安装：`pip install numpy scipy scikit-learn matplotlib`
  4. 安装完成后验证导入：
     ```python
     import numpy; import scipy; import sklearn
     print(f"numpy={numpy.__version__}, scipy={scipy.__version__}, sklearn={sklearn.__version__}")
     ```
  5. 若全部不可用且安装失败 → 走 GitHub 搜索路径
- [ ] 路径判断：用户给的是数据点/设计矩阵，还是要求从 GitHub 找代码
- [ ] 数据准备：确保 x, y 为等长 numpy 数组，无 NaN/Inf
- [ ] 问题识别：判断是线性、多项式、自定义函数、带约束还是贝叶斯拟合
- [ ] 工具选择：优先使用可用工具（scipy.curve_fit > numpy.linalg.lstsq > numpy.polyfit > scikit-learn > lmfit > cvxpy > iminuit > nlopt > jaxopt > emcee > statsmodels > GitHub 搜索）
- [ ] 拟合执行：调用相应函数，捕获可能异常
- [ ] 结果验证：计算残差、R^2，可视化检查拟合效果

## 执行流程（三条路径）

```mermaid
flowchart LR
  A[Design_matrix_X_y]
  B[Raw_xy_points]
  C[GitHub_search]
  A --> A1[Solve_via_lstsq_or_Ridge]
  B --> B1[Identify_linear_poly_or_custom]
  B1 --> B2[Choose_method]
  B2 --> B3[Fit_and_report]
  A1 --> B3
  C --> C1[Search_GitHub_for_fitting_code]
  C1 --> C2[Fetch_and_adapt_code]
  C2 --> C3[Run_and_report]
```

### 路径 A：已有设计矩阵 X, y

1. 核对维度：`X` 的行数与 `y` 长度一致。
2. 直接用 `np.linalg.lstsq`、`Ridge`、`Lasso` 求解。

### 路径 B：原始 (x, y) 数据点

用户未给设计矩阵时，按下面交付物顺序推进：

| 步骤 | 内容 |
|------|------|
| 1. 重述 | 用一两句话复述拟合需求，便于用户确认。 |
| 2. 方法选择 | 线性/多项式/自定义函数？若未指定，默认线性。 |
| 3. 拟合 | 调用相应函数，捕获可能异常。 |
| 4. 评估 | 给出 R^2、残差、参数估计及误差。 |

### 路径 C：GitHub 搜索开源代码

当本地不可用科学计算库（numpy/scipy 出问题），**或用户明确要求从 GitHub 找代码**时，走此路径。

**Step 1：搜索**
用 WebSearch 搜索 GitHub，关键词格式：
```
site:github.com least squares fitting python <问题特征>
```
例如：`site:github.com least squares polynomial fitting python`、`site:github.com weighted least squares regression python`

**Step 2：筛选**
- 优先选择 Star 数高、近期更新、有 README 的仓库
- 优先选择纯 Python + numpy 实现（无需编译）
- 确认代码支持当前问题类型（线性/多项式/自定义函数）

**Step 3：获取代码**
用 WebFetch 抓取仓库的 README 和关键 Python 文件，理解其 API 和调用方式。

**Step 4：适配与运行**
- 将用户数据转化为该代码要求的输入格式
- 编写调用脚本，运行拟合
- 若代码有 bug 或不适配，向用户说明并尝试修复

**Step 5：报告**
按下方输出模板给出结果，并注明代码来源（GitHub URL）。

## 输出模板（推荐）

回答尽量按以下模板组织：

```markdown
### 环境与依赖
- Python 版本：3.x.x
- 环境检测结果：
  - [已安装] numpy 2.x.x
  - [已安装] scipy 1.x.x
  - [已安装] scikit-learn 1.x.x
  - [未安装] statsmodels — 用户选择不安装（非必需）
  - [未安装] lmfit — pip install lmfit (1.8s, 安装成功 ✓)
- 安装操作记录：
  - pip install lmfit → 成功 (version 1.3.2)
- 选用工具：scipy.optimize.curve_fit

### 问题重述
...

### 拟合方法
- 模型类型：...
- 求解器/库：...

### 拟合结果
- 参数：...
- 参数误差：...

### 拟合质量
- R^2 = ...
- 残差平方和 = ...
- RMSE = ...

### 诊断信息
- 条件数：...
- 求解时间：...
- 拟合方法：...

### 可视化建议
...
```

## 歧义与澄清

- **何时提问**：
  - 未指定多项式阶数时："需要几阶多项式拟合？"
  - 未指定正则化强度时："正则化参数 alpha 设为多少？"
  - 自定义函数缺少初始参数时："请提供参数初始猜测值"
- **何时假设**：
  - 未指定模型类型时，默认用线性拟合
  - 未提供权重时，假设等权重
  - 未指定正则化时，不使用正则化
- **常见歧义处理**：
  1. "拟合曲线"：默认为 2 阶多项式，可询问是否接受
  2. "精确拟合"：使用更高阶多项式但警告过拟合风险
  3. "防止过拟合"：自动添加 L2 正则化 (Ridge)
  4. "特征选择"：建议 L1 正则化 (Lasso)

## 范围与边界（本 skill 边界）

### 能做什么

- 线性/多项式最小二乘（<= 20 阶）
- 自定义非线性函数拟合（参数 <= 10 个）
- 加权最小二乘（已知方差或权重）
- 正则化回归（Ridge, Lasso, ElasticNet）
- 带约束的最小二乘（通过 cvxpy 或 iminuit）
- MCMC 贝叶斯拟合（通过 emcee）
- 中小规模数据（样本数 <= 10^5，特征数 <= 1000）

### 不能做什么

- 非高斯误差的最大似然估计
- 大规模数据拟合（需要在线/分布式算法）
- 非最小二乘的鲁棒回归（如 Huber, RANSAC）——可用 scikit-learn
- 自动模型选择（需人工指定模型形式）

### 超出范围时如何告知

- 建议替代工具：`statsmodels`（统计推断）、`lmfit`（高级拟合）
- 大规模数据用 `sklearn.linear_model.SGDRegressor`
- 提供简化建议：降维、抽样、使用更简单模型

## 环境与导入

```python
import numpy as np
import scipy
from scipy.optimize import curve_fit, least_squares

# 机器学习（正则化回归）
import sklearn
from sklearn.linear_model import LinearRegression, Ridge, Lasso, ElasticNet

# 统计推断
import statsmodels.api as sm        # 完整统计输出（p 值、置信区间）
import lmfit                        # 高级非线性拟合（参数约束、模型比较）

# 可视化
import matplotlib.pyplot as plt

# 带约束拟合
import cvxpy as cvx                 # Apache 2.0, 凸优化约束拟合

# 高级非线性优化
import iminuit                      # MIT, CERN Minuit 非线性优化
import nlopt                        # LGPL, 非线性优化库（多算法）

# JAX 生态（自动微分 + 优化）
import jax                          # Apache 2.0, 自动微分
import jaxopt                       # JAX 优化工具

# MCMC 贝叶斯拟合
import emcee                        # MIT, 仿射不变 MCMC 采样器
```

## 多工具支持

本 skill 支持多种拟合工具。工具优先级：**scipy.curve_fit > numpy.linalg.lstsq > numpy.polyfit > scikit-learn > lmfit > cvxpy > iminuit > nlopt > jaxopt > emcee > statsmodels > GitHub 搜索**。

---

### Tier 1：核心工具（零依赖，全覆盖）

#### numpy.linalg.lstsq（线性最小二乘，零额外依赖）

```python
import numpy as np

# 设计矩阵 X (m x n)，观测值 y (m,)
beta, residuals, rank, s = np.linalg.lstsq(X, y, rcond=None)
y_pred = X @ beta
r2 = 1 - np.sum((y - y_pred)**2) / np.sum((y - np.mean(y))**2)
```

特点：无需额外安装、直接求解正规方程、适合线性模型。

#### numpy.polyfit / polyval（多项式拟合）

```python
coeffs = np.polyfit(x, y, deg=2)
y_pred = np.polyval(coeffs, x)
```

特点：一线多项式拟合、自动处理 Vandermonde 矩阵、适合光滑趋势。

#### scipy.optimize.curve_fit（自定义非线性拟合）

```python
from scipy.optimize import curve_fit

def model(x, a, b, c):
    return a * np.exp(-b * x) + c

popt, pcov = curve_fit(model, x, y, p0=[1.0, 1.0, 0.0], method='trf')
perr = np.sqrt(np.diag(pcov))
```

特点：自定义函数形式、支持 `lm`/`trf`/`dogbox` 三种方法、
`trf` 适合复杂模型（如有理函数）、支持参数边界。

#### scipy.optimize.least_squares（通用非线性最小二乘）

```python
from scipy.optimize import least_squares

def residuals(params, x, y):
    return y - model(x, *params)

result = least_squares(residuals, x0=[...], args=(x, y),
                       bounds=([lower], [upper]), method='trf')
```

特点：更灵活的残差定义、支持多种方法（`trf`/`dogbox`/`lm`）、
支持稀疏 Jacobian、可处理大规模问题。

---

### Tier 2：扩展工具（统计推断 + 高级拟合）

#### scikit-learn（正则化回归，机器学习生态）

```python
from sklearn.linear_model import LinearRegression, Ridge, Lasso, ElasticNet
from sklearn.preprocessing import StandardScaler

scaler = StandardScaler()
Xs = scaler.fit_transform(X)

ridge = Ridge(alpha=1.0).fit(Xs, y)
lasso = Lasso(alpha=0.1, max_iter=10000).fit(Xs, y)
elastic = ElasticNet(alpha=0.1, l1_ratio=0.5).fit(Xs, y)
```

安装：`pip install scikit-learn`
特点：支持 Ridge (L2)、Lasso (L1)、ElasticNet (L1+L2)、
交叉验证自动选 alpha、标准化预处理、特征选择。

#### statsmodels（统计推断增强）

当用户需要 p 值、置信区间、ANOVA 等完整统计输出时使用：

```python
import statsmodels.api as sm

X = sm.add_constant(x)  # 添加截距
model = sm.OLS(y, X)
results = model.fit()
print(results.summary())  # 完整统计报告
print(results.pvalues)    # 各参数 p 值
print(results.conf_int()) # 置信区间
print(results.rsquared)   # R^2
print(results.aic, results.bic)  # 信息准则
```

安装：`pip install statsmodels`
特点：R 风格完整输出、p 值/t 检验/F 检验、残差诊断（DW/d 检验等）、
信息准则（AIC/BIC）、异方差稳健标准误。

#### lmfit（高级非线性拟合）

当 curve_fit 不够灵活时（需参数约束、多模型比较等）：

```python
from lmfit import Model

def func(x, a, b, c):
    return a * np.exp(-b * x) + c

model = Model(func)
params = model.make_params(a=5, b=1, c=0)
params['a'].set(min=0)  # 参数约束
params['b'].set(min=0, max=10)
result = model.fit(y, params, x=x)
print(result.fit_report())  # 包含误差、相关性、卡方
print(result.best_values)   # 最优参数
print(result.covar)         # 协方差矩阵
```

安装：`pip install lmfit`
特点：参数约束（min/max/expr/vary）、多模型比较、支持复合模型、
内置多种谱线模型（Gaussian/Lorentzian/Voigt）、自定义目标函数。

#### cvxpy（带约束最小二乘）

当参数有线性或二次约束时（如非负性、总和约束、参数关系）：

```python
import cvxpy as cvx

# 约束最小二乘：min ||A x - b||_2  s.t. x >= 0, sum(x) == 1
x = cvx.Variable(n)
objective = cvx.Minimize(cvx.norm(A @ x - b, 2))
constraints = [x >= 0, cvx.sum(x) == 1]
prob = cvx.Problem(objective, constraints)
prob.solve(solver=cvx.CLARABEL)

# 或带二次正则化：min ||A x - b||_2^2 + lambda * ||x||_2^2
x = cvx.Variable(n)
objective = cvx.Minimize(cvx.sum_squares(A @ x - b) + lam * cvx.sum_squares(x))
prob = cvx.Problem(objective)
prob.solve()
```

安装：`pip install cvxpy`
特点：凸约束下的最小二乘、参数的线性/二次/锥约束、多求解器后端、
SOCP/SDP 均可处理、适合物理约束（如浓度非负、概率和为1）。

---

### Tier 3：高级优化工具

#### iminuit（CERN Minuit，非线性优化）

```python
from iminuit import Minuit
from iminuit.cost import LeastSquares

# 使用 LeastSquares 代价函数
least_squares_cost = LeastSquares(x, y, yerr, model)
m = Minuit(least_squares_cost, a=1.0, b=1.0, c=0.0)
m.limits['a'] = (0, None)  # 参数边界
m.migrad()                  # 梯度优化
m.hesse()                   # Hesse 误差矩阵
print(m.values, m.errors)
print(m.covariance)         # 参数协方差
print(m.fval)               # 目标函数值
```

安装：`pip install iminuit`
特点：CERN ROOT 团队开发（MIT 许可证）、robust 非线性优化、
支持参数边界、支持 Likelihood 和 LeastSquares 代价函数、
提供 Minos 不对称误差、profile 轮廓扫描、Pythonic 接口。

#### nlopt（多算法非线性优化）

```python
import nlopt

def objective(params, grad):
    # 返回残差平方和
    pred = model(x, *params)
    rss = np.sum((y - pred)**2)
    if grad.size > 0:
        # 提供梯度（可选，加速收敛）
        pass
    return rss

opt = nlopt.opt(nlopt.LN_BOBYQA, n_params)  # BOBYQA 无导数优化
# 或 opt = nlopt.opt(nlopt.LD_LBFGS, n_params)  # LBFGS 梯度优化
opt.set_min_objective(objective)
opt.set_lower_bounds(lower_bounds)
opt.set_upper_bounds(upper_bounds)
opt.set_ftol_rel(1e-8)
params = opt.optimize(initial_guess)
```

安装：`pip install nlopt`
特点：MIT/LGPL 许可证、支持数十种优化算法（局部/全局、有梯度/无梯度）、
支持不等式约束、C/C++/Fortran/Python 多语言绑定、
NLOPT_LN_BOBYQA（无导数）和 NLOPT_LD_LBFGS（梯度）最常用。

#### jaxopt（JAX 优化，自动微分）

```python
import jax.numpy as jnp
import jaxopt

def residuals(params):
    a, b, c = params
    return y - (a * jnp.exp(-b * x) + c)

def rss(params):
    res = residuals(params)
    return jnp.sum(res**2)

# 用自动微分进行梯度优化
solver = jaxopt.ScipyMinimize(fun=rss, method="L-BFGS-B")
result = solver.run(init_params=jnp.array([1.0, 1.0, 0.0]))
print(result.params, result.state.fun_val)
```

安装：`pip install jax jaxopt`
特点：Apache 2.0 许可证、自动微分（无需手写梯度）、
支持 GPU/TPU 加速、多种优化器（L-BFGS、Gauss-Newton、Levenberg-Marquardt）、
适合需要梯度的精确拟合和大型参数问题。

---

### Tier 4：贝叶斯拟合

#### emcee（MCMC 贝叶斯参数估计）

```python
import emcee

def log_prior(params):
    # 定义先验分布
    a, b, c = params
    if 0 < a < 10 and 0 < b < 5:
        return 0.0
    return -np.inf

def log_likelihood(params, x, y, yerr):
    model_y = model(x, *params)
    return -0.5 * np.sum((y - model_y)**2 / yerr**2 + np.log(yerr**2))

def log_probability(params, x, y, yerr):
    lp = log_prior(params)
    if not np.isfinite(lp):
        return -np.inf
    return lp + log_likelihood(params, x, y, yerr)

# 初始化 walkers
nwalkers, ndim = 32, 3
p0 = np.array([1.0, 1.0, 0.0]) + 1e-3 * np.random.randn(nwalkers, ndim)

sampler = emcee.EnsembleSampler(nwalkers, ndim, log_probability,
                                args=(x, y, yerr))
sampler.run_mcmc(p0, 5000, progress=True)

# 获取后验
flat_samples = sampler.get_chain(discard=1000, thin=10, flat=True)
for i, name in enumerate(['a', 'b', 'c']):
    mcmc = np.percentile(flat_samples[:, i], [16, 50, 84])
    q = np.diff(mcmc)
    print(f"{name} = {mcmc[1]:.3f} (+{q[1]:.3f} / -{q[0]:.3f})")
```

安装：`pip install emcee`
特点：MIT 许可证、仿射不变 MCMC 采样器（无需调 proposal scale）、
支持多线程并行、工业界广泛使用、适合参数后验分布和不确定性量化、
可与 corner.py 结合绘制参数协方差图。

---

### 工具选择指南

| 工具 | 安装方式 | 授权 | 适用场景 | 特色功能 |
|------|---------|------|----------|----------|
| numpy.linalg.lstsq | 内置 | BSD | 线性最小二乘 | 零依赖、直接求解 |
| numpy.polyfit | 内置 | BSD | 多项式拟合 | 一线命令 |
| **scipy.curve_fit** | `pip install scipy` | **BSD** | **非线性拟合首选** | **trf/lm/dogbox 三方法** |
| scipy.least_squares | 内置 scipy | BSD | 通用非线性 LS | 稀疏 Jacobian、bounds |
| scikit-learn | `pip install scikit-learn` | BSD | 正则化回归 | Ridge/Lasso/ElasticNet |
| statsmodels | `pip install statsmodels` | BSD | 统计推断 | R 风格输出、p 值 |
| lmfit | `pip install lmfit` | BSD | 高级拟合 | 参数约束、复合模型 |
| cvxpy | `pip install cvxpy` | Apache 2.0 | 约束拟合 | 线性和凸约束 |
| iminuit | `pip install iminuit` | MIT | 非线性优化 | Minos 不对称误差 |
| nlopt | `pip install nlopt` | MIT/LGPL | 多算法优化 | 40+ 算法支持 |
| jaxopt | `pip install jax jaxopt` | Apache 2.0 | 自动微分优化 | GPU 加速、精确梯度 |
| emcee | `pip install emcee` | MIT | MCMC 贝叶斯 | 仿射不变、不确定性量化 |

### 自动检测与降级策略

Agent 应按以下顺序尝试导入并使用拟合工具：

```
1. from scipy.optimize import curve_fit → 非线性拟合首选
2. numpy.linalg.lstsq → 线性拟合
3. numpy.polyfit → 多项式拟合
4. from sklearn.linear_model import Ridge, Lasso → 正则化
5. import lmfit → 高级非线性（参数约束）
6. import cvxpy → 带约束最小二乘
7. import iminuit → Minuit 非线性优化
8. import nlopt → 多算法优化
9. import jaxopt → JAX 自动微分优化
10. import emcee → MCMC 贝叶斯
11. import statsmodels → 统计推断
12. 以上均不可用 → 走路径 C：GitHub 搜索开源代码
```

## 接口速查

```python
# 1. 线性最小二乘
np.linalg.lstsq(X, y, rcond=None)

# 2. 多项式拟合
coeffs = np.polyfit(x, y, deg=2)
y_pred = np.polyval(coeffs, x)

# 3. 自定义函数拟合
from scipy.optimize import curve_fit
popt, pcov = curve_fit(f, x, y, p0=[...], method='trf')

# 4. 非线性最小二乘
from scipy.optimize import least_squares
result = least_squares(fun, x0, args=(...), method='trf')

# 5. 正则化回归
from sklearn.linear_model import Ridge, Lasso
Ridge(alpha=1.0).fit(X, y)
Lasso(alpha=0.1).fit(X, y)

# 6. 约束最小二乘
import cvxpy as cvx
prob = cvx.Problem(cvx.Minimize(cvx.norm(A@x - b)), constraints)
prob.solve()

# 7. 高级非线性
from iminuit import Minuit; from iminuit.cost import LeastSquares
m = Minuit(LeastSquares(x, y, yerr, model), a=1.0, b=1.0); m.migrad()

# 8. MCMC
import emcee
sampler = emcee.EnsembleSampler(nwalkers, ndim, log_prob, args=(x, y, yerr))
```

## 依赖

```bash
# 核心（必装）
pip install numpy scipy matplotlib scikit-learn

# 扩展（选装）
pip install statsmodels lmfit cvxpy

# 高级优化（选装）
pip install iminuit nlopt jax jaxopt

# 贝叶斯（选装）
pip install emcee corner
```

## 错误处理

1. **奇异矩阵**：检测条件数，建议正则化或减少特征
2. **不收敛**：提供更好的初始值，增加最大迭代次数，切换方法（`lm` → `trf`）
3. **数值溢出**：缩放数据（标准化），使用 double 精度
4. **过拟合警告**：当阶数 >= 样本数/3 时警告
5. **curve_fit `lm` 失败**：对有理函数等复杂模型，`lm` 容易陷入局部极小值——换用 `method='trf'`
6. **有理函数多极点**：尝试多组初值 + `trf`，仍不行用 `differential_evolution` 全局搜索

## 建模示例

详见 [examples.md](examples.md)，包含 8 个完整示例（线性拟合、多项式拟合、指数衰减、Ridge 正则化、加权最小二乘、非线性最小二乘、Lasso 特征选择、有理函数拟合 NIST StRD）。

``````

### [skills/scientific-computing-reproduction/SKILL.md](https://github.com/VeryMath/AI4Math-Computational-Mathematics/blob/3dd9b6b9c4eaf19cd92e0c025a4427b0fbe99256/skills/scientific-computing-reproduction/SKILL.md)

``````markdown
---
name: scientific-computing-reproduction
description: Use when reproducing, deploying, diagnosing, tuning, visualizing, or reporting computational math research code with a coding agent
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Scientific Computing Reproduction

This repository is a Skill-first computational math reproduction and tuning skill pack for coding agents. This file is a compatibility entrypoint for the shared Skill layer.

## Entry Point

Start end-to-end work from:

```text
skills/computational_math_reproduction_workflow_skill/SKILL.md
```

Resolve either the public kebab-case `skill_name` or the existing underscore `name` with `python3 -m skills.registry <name>`; both point to the same directory. Use `skills/registry.yaml` to route to domain, runtime, environment, diagnosis, tuning, visualization, review, and reporting Skills.

This root `SKILL.md` is not the workflow driver. It is a compatibility entrypoint for platforms that expect one top-level Skill file.

## Platform Adapters

| Platform | Adapter |
| --- | --- |
| Codex plugin | `.codex-plugin/plugin.json` |
| Codex local skills | `.codex/INSTALL.md` |
| Claude Code | `.claude-plugin/plugin.json`, `CLAUDE.md` |
| Cursor | `.cursor-plugin/plugin.json` |
| OpenCode | `.opencode/INSTALL.md` |
| Gemini CLI | `GEMINI.md` |
| Agent contract | `AGENTS.md` |

All adapters point back to the shared Skill layer under `skills/`. Do not fork workflow behavior into platform-specific files.

## Operating Boundary

- Keep durable artifacts under `outputs/{run_id}/`.
- Ask before consequential execution, source edits, dependency changes, long runs, tuning, or final conclusions.
- Use `matlab_runtime_skill` to pass MATLAB work to the external `matlab-runner`; keep reproduction decisions and result interpretation in this workflow.
- Use scripts and hooks only as optional helpers; they are not the workflow driver.

``````

### [skills/scientific-computing-reproduction/skills/algorithm_discovery_skill/SKILL.md](https://github.com/VeryMath/AI4Math-Computational-Mathematics/blob/3dd9b6b9c4eaf19cd92e0c025a4427b0fbe99256/skills/scientific-computing-reproduction/skills/algorithm_discovery_skill/SKILL.md)

``````markdown
---
name: algorithm-discovery-skill
description: This skill should be used when the user asks to search for external algorithms, find related implementations, discover alternative approaches, or look up papers and code for computational math optimization methods.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Algorithm Discovery Skill

Use this Skill when Codex needs to search external sources such as papers, project pages, and GitHub repositories for algorithm implementations relevant to a computational math task.

For end-to-end computational math research-code reproduction workflows, this Skill should be selected by `computational_math_reproduction_workflow_skill` rather than used as the first entrypoint.

## Codex-Native Workflow

1. Restate the problem type, algorithm family, target metrics, and implementation constraints from the user goal or existing reproduction evidence.
2. Search with Codex-native browser, web, or GitHub tools first.
3. Rank candidates by algorithm match, runnable code availability, license or access risk, likely entrypoints, dependencies, and expected reproduction effort.
4. Write compact candidate notes under the run directory when durable evidence is useful.
5. Present ranked candidates to the human and wait for selection before fetching, cloning, or executing any external source.

## Optional Helper

`skills/algorithm_discovery_skill/scripts/external_search.py` is an optional helper for structured persistence or batch querying. It is not a workflow driver.

The helper can write `algorithm_candidates.json` with ranked candidates when Codex already has a structured task description and wants a repeatable artifact. Prefer native search in conversation unless the helper makes the evidence easier to reproduce.

``````

### [skills/scientific-computing-reproduction/skills/auto_tuning_skill/SKILL.md](https://github.com/VeryMath/AI4Math-Computational-Mathematics/blob/3dd9b6b9c4eaf19cd92e0c025a4427b0fbe99256/skills/scientific-computing-reproduction/skills/auto_tuning_skill/SKILL.md)

``````markdown
---
name: auto-tuning-skill
description: This skill should be used when the user asks to tune parameters, run hyperparameter search, optimize algorithm settings, or find the best configuration for a computational math method.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Auto Tuning Skill

Use this Skill after a computational math reproduction has succeeded or partially succeeded and the human has approved tuning. Codex proposes the tuning plan from the reproduction evidence, explains the parameter space and budget, and waits for approval before running experiments.

This Skill is not a first entrypoint and is not launched through a user-facing CLI pipeline. For end-to-end work, `computational_math_reproduction_workflow_skill` selects this Skill when tuning becomes appropriate.

## Tuning Gate

Tuning must not start until:

- reproduction has succeeded or produced enough partial evidence to define a meaningful metric;
- Codex writes `tuning/tuning_plan.md`;
- the human approves the tuning plan in conversation or through an approval log.

Budget increases, expanded parameter spaces, dependency changes, and source edits require another approval.

## Output Layout

Put tuning artifacts under the run directory:

```text
tuning/
├── tuning_plan.md
├── tuning_results.csv
├── best_parameters.json
├── tuning.log
├── tuning_figures/
└── TUNING_SUMMARY.md
```

## Optional Helper

`skills/auto_tuning_skill/scripts/experiment_runner.py` is an optional helper for repeatable grid search or random search after approval. It is a tool Codex may call, not the workflow driver.

Typical helper use:

```bash
python -m skills.auto_tuning_skill.scripts.experiment_runner \
  --source /path/to/repo \
  --param-space /path/to/parameter_space.yaml \
  --budget 20 \
  --out outputs/<run_id>/tuning \
  --method random_search \
  --require-approval tuning_plan
```

The helper writes `tuning_results.csv` and `best_parameters.json`. Codex should also keep a concise `tuning.log`, generate figures under `tuning/tuning_figures/` when metrics are available, and write `TUNING_SUMMARY.md`.

## Workflow

1. Read the reproduction evidence: command, metrics, logs, runtime, residuals, failures, and limitations.
2. Decide whether tuning is meaningful. If reproduction failed completely, return to failure diagnosis instead.
3. Draft `tuning/tuning_plan.md` with parameter space, search method, budget, objective metric, constraints, stop conditions, and risks.
4. Ask the human to `approve`, `revise`, `reject`, or `skip`.
5. Run only the approved tuning scope, optionally using `experiment_runner.py --require-approval tuning_plan`.
6. Save `tuning_results.csv`, `best_parameters.json`, `tuning.log`, and any figures.
7. Write `tuning/TUNING_SUMMARY.md` with best parameters, metric evidence, failed trials, and whether the result changes the reproduction conclusion.

``````

### [skills/scientific-computing-reproduction/skills/computational_math_domain_skill/SKILL.md](https://github.com/VeryMath/AI4Math-Computational-Mathematics/blob/3dd9b6b9c4eaf19cd92e0c025a4427b0fbe99256/skills/scientific-computing-reproduction/skills/computational_math_domain_skill/SKILL.md)

``````markdown
---
name: computational-math-domain-skill
description: Use when classifying a computational math repository or task into a broad domain before choosing specialist Skills, references, runtimes, and validation evidence.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Computational Math Domain Skill

This Skill routes a user goal, paper code repository, or local source tree into a broad computational math domain. It keeps the project from creating one Skill per domain too early: most domains begin as reference cards here, and only become standalone specialist Skills after they need their own workflow, scripts, failure modes, and evals.

For end-to-end reproduction workflows, this Skill is selected by `computational_math_reproduction_workflow_skill` before deeper specialist Skills.

## When To Use

- A repository may be computational math, but the specific domain is unclear.
- The user asks for reproduction beyond continuous optimization.
- The source includes MATLAB, Python, Julia, C++, or mixed-language numerical code.
- A run plan needs domain-specific evidence or validation criteria before execution.

## When Not To Use

- The domain is already known and a mature specialist Skill exists.
- The task is only runtime setup, such as MATLAB MCP configuration. Use `matlab_environment_setup_skill` for requested setup; `matlab_runtime_skill` delegates MATLAB work to the shared `matlab-runner`.

## Domain Routing

Read `references/INDEX.md` first. It routes observable signals to compact domain cards:

- continuous optimization;
- numerical linear algebra;
- differential equations;
- PDE/FEM;
- stochastic simulation;
- inverse problems.

Continuous optimization is currently the first mature specialist domain. If the index routes to continuous optimization with enough evidence, continue with `continuous_optimization_skill`.

## Workflow

1. Inspect README, paper notes, scripts, dependency files, example commands, and output names.
2. Use `references/INDEX.md` to identify candidate domains.
3. Read only the relevant domain cards.
4. Record evidence, uncertainty, expected validation signals, and likely runtime requirements.
5. Route to mature specialist Skills when available; otherwise keep the domain card as guidance for `repo_reproduction_skill`, `failure_diagnosis_skill`, `visualization_skill`, and `report_generation_skill`.

## Output Contract

In conversation or in `plan.md`, summarize:

- candidate domain;
- source evidence;
- likely runtime backend;
- expected evidence for reproduction;
- domain-specific failure risks;
- whether a mature specialist Skill exists.

If evidence is ambiguous, ask for human review before treating the classification as settled.

``````

### [skills/scientific-computing-reproduction/skills/computational_math_reproduction_workflow_skill/SKILL.md](https://github.com/VeryMath/AI4Math-Computational-Mathematics/blob/3dd9b6b9c4eaf19cd92e0c025a4427b0fbe99256/skills/scientific-computing-reproduction/skills/computational_math_reproduction_workflow_skill/SKILL.md)

``````markdown
---
name: computational-math-reproduction-workflow-skill
description: Use when a user starts an end-to-end computational math research-code reproduction, deployment, tuning, visualization, or reporting workflow with a coding agent.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Computational Math Reproduction Workflow Skill

This is the default entrypoint for open-source users of the computational math research-code reproduction system. The repository is Skill-first and Codex-native: Codex reads the relevant Skills, inspects the source, explains evidence in conversation, writes compact review artifacts, and waits for human approval before consequential execution.

Codex is the primary reference operator for this protocol, but the artifact contract is agent-neutral. Other coding agents can follow the same Skill documents, review artifacts, approval records, and evidence rules.

Scripts are tools, not drivers. They may help with local execution, logging, plotting, approval records, or repeatable toy checks, but there is no user-facing CLI pipeline and no command-line orchestrator that defines the workflow.

## When To Use

Use this Skill before any end-to-end task involving:

- computational math code reproduction or repository analysis
- external algorithm discovery
- environment deployment
- experiment execution
- failure diagnosis
- automatic tuning
- convergence or tuning visualization
- final report generation

For a narrow one-off task, Codex may use a specialist Skill directly. For any workflow that crosses stages, return here first.

## Default Flow

The default workflow is compact and conversation-led:

```
user goal
  -> Codex reads relevant Skills
  -> Codex inspects/searches source
  -> Codex writes plan.md
  -> human approves
  -> Codex runs minimal reproduction
  -> repair_plan.md only if needed (source/dependency/entrypoint/data changes)
  -> RUN_SUMMARY.md
  -> optional tuning: human approves tuning_plan.md first
  -> tuning runs under tuning/
  -> tuning/TUNING_SUMMARY.md
```

Process reasoning stays in conversation. Durable files are only for:

- user decisions (`plan.md`, `repair_plan.md`, `tuning/tuning_plan.md`)
- reproducibility evidence (`logs/run.log`, `results/`, `figures/`, `patches/`)
- summaries (`RUN_SUMMARY.md`, `tuning/TUNING_SUMMARY.md`)

No raw context dumps. No checkpoint directory by default.

## Default Output Tree

```
outputs/{run_id}/
├── plan.md
├── RUN_SUMMARY.md
├── logs/
│   └── run.log
├── results/
├── figures/
├── patches/
└── tuning/                    # only when tuning is approved
    ├── tuning_plan.md
    ├── tuning_results.csv
    ├── best_parameters.json
    ├── tuning.log
    ├── tuning_figures/
    └── TUNING_SUMMARY.md
```

`repair_plan.md` is generated only when source edits, dependency changes, adapters, or entrypoint changes are needed.

## Required Start Sequence

1. Understand the user goal: search, reproduce, deploy, tune, report, or a combination.
2. Select domain, runtime, and workflow Skills using `references/skill_routing.md`.
3. Inspect the source or search candidates with Codex-native tools first.
4. Use `computational_math_domain_skill` when the computational math domain is not already known.
5. For MATLAB work, use `matlab_runtime_skill` to load the shared `matlab-runner`. Use `matlab_environment_setup_skill` only when the user requests environment configuration; the runner owns runtime checks and execution.
6. Write `outputs/{run_id}/plan.md` with the task interpretation, candidate command, risks, timeout, and expected evidence.
7. Summarize the plan in conversation and wait for `approve / revise / reject / skip`.

## Conversation Playbook

1. Generate a stable `run_id` when the user has not provided one. Prefer a short descriptive name plus date or a numbered `run_###` directory under `outputs/`.
2. Inspect files, dependency manifests, candidate entrypoints, metrics, language/runtime evidence, and domain evidence directly.
3. Route to domain, runtime, and workflow Skills. Record selected Skills in conversation.
4. Write `plan.md` before execution. Include the minimal reproduction command, why it is selected, risk level, timeout, expected outputs, and what will be logged.
5. Ask for exactly one of `approve`, `revise`, `reject`, or `skip`.
6. After approval, execute only the approved minimal reproduction. Log stdout/stderr to `logs/run.log`.
7. If execution fails or repair is needed, write `repair_plan.md`, explain the evidence in conversation, and ask for approval before source edits, dependency changes, adapters, or entrypoint changes.
8. Write `RUN_SUMMARY.md` with reproduction status, logs, metrics, limitations, and next options.
9. Propose tuning only after reproduction succeeds or partially succeeds. Write `tuning/tuning_plan.md`, ask for approval, and only then run tuning under `tuning/`.
10. Write `tuning/TUNING_SUMMARY.md` after approved tuning. Ask for final acknowledgment before accepting conclusions.

## Human Gates

Pause for human confirmation before you:

- execute external code
- install or upgrade dependencies
- create an adapter or wrapper
- modify source
- replace an entrypoint or data
- start tuning
- expand tuning budget
- accept a final conclusion

Logs, metrics, figures, tuning summaries, and best programs are evidence, not
proof. If a reproduction or tuning result creates a theorem claim or proof
obligation, route it to `rethlas-proving` or `lean-formalization`.

## Specialist Routing

- Use `algorithm_discovery_skill` when the user asks Codex to search for external algorithms or implementations.
- Use `computational_math_domain_skill` to classify broad computational math domains before choosing mature specialist Skills.
- Use `continuous_optimization_skill` when the domain card or source evidence points to ADMM, PPA, proximal gradient, primal-dual, augmented Lagrangian, or related methods.
- Use `matlab_environment_setup_skill` for requested MATLAB/MCP environment configuration.
- Use `matlab_runtime_skill` to pass MATLAB files, reproduction context, and user constraints to the shared `matlab-runner`, then collect its actual results.
- Use `repo_reproduction_skill` for repository analysis, run planning, execution, and result collection.
- Use `environment_deployment_skill` for dependency and runtime reports.
- Use `failure_diagnosis_skill` when a run fails or repair is needed.
- Use `auto_tuning_skill` only after reproduction succeeds or partially succeeds and the human approves tuning.
- Use `visualization_skill` when convergence or tuning metrics can be plotted.
- Use `report_generation_skill` for `plan.md`, `RUN_SUMMARY.md`, and tuning summaries.
- Use `human_review_skill` only when durable approval logs are needed for risk operations.

## References

- `references/skill_routing.md`: map user intent and stages to specialist Skills.

## Acceptance

A coding agent can start from a natural-language goal, read the Skills, inspect or search the source, write `plan.md`, wait for approval, run a minimal reproduction, produce `RUN_SUMMARY.md`, and optionally run approved tuning under `tuning/` without invoking a user-facing CLI pipeline.

``````

### [skills/scientific-computing-reproduction/skills/continuous_optimization_skill/SKILL.md](https://github.com/VeryMath/AI4Math-Computational-Mathematics/blob/3dd9b6b9c4eaf19cd92e0c025a4427b0fbe99256/skills/scientific-computing-reproduction/skills/continuous_optimization_skill/SKILL.md)

``````markdown
---
name: continuous-optimization-skill
description: This skill should be used when the user asks to detect what algorithm family a piece of code uses, identify optimization methods, or classify computational math approaches such as ADMM, PPA, proximal gradient, or primal-dual methods.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Continuous Optimization Skill

Detects continuous optimization algorithm families in source code using regex pattern matching.

For end-to-end computational math research-code reproduction workflows, this Skill should be selected by `computational_math_reproduction_workflow_skill` rather than used as the first entrypoint.

## Script

### algorithm_detector
Input: `--source <path>`. Output: `algorithm_detection.json`

Detects: ADMM, PPA, proximal gradient, primal-dual, augmented Lagrangian, gradient descent, coordinate descent.

```bash
python -m skills.continuous_optimization_skill.scripts.algorithm_detector --source /path/to/repo --out /path/to/output
```

## Workflow

1. Run against the target source directory
2. Review detected algorithm and confidence
3. If confidence is low, ask user for clarification about the algorithm family
4. Feed the detected algorithm into repo_reproduction_skill or auto_tuning_skill as context

``````

### [skills/scientific-computing-reproduction/skills/environment_deployment_skill/SKILL.md](https://github.com/VeryMath/AI4Math-Computational-Mathematics/blob/3dd9b6b9c4eaf19cd92e0c025a4427b0fbe99256/skills/scientific-computing-reproduction/skills/environment_deployment_skill/SKILL.md)

``````markdown
---
name: environment-deployment-skill
description: This skill should be used when the user asks to set up an environment, check dependencies, prepare deployment, or analyze how to run code in a specific computational environment.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Environment Deployment Skill

Analyzes a repository's dependencies and recommends a deployment strategy.

For end-to-end computational math research-code reproduction workflows, this Skill should be selected by `computational_math_reproduction_workflow_skill` rather than used as the first entrypoint.

## Script

### environment_reporter
Input: `--source <path>`, `--out <path>`, `--run-role <controller|reproduction>`
- `controller`: uses shared `ai4math` conda environment
- `reproduction`: uses isolated venv

Output: `deployment_plan.json` and `environment_report.md`

```bash
python -m skills.environment_deployment_skill.scripts.environment_reporter --source /path/to/repo --out /path/to/output --run-role controller
```

## Workflow

1. Run against the source repository
2. Review deployment plan and warnings
3. Ask user to confirm or adjust the deployment strategy
4. Propose installation commands for user approval

``````

### [skills/scientific-computing-reproduction/skills/failure_diagnosis_skill/SKILL.md](https://github.com/VeryMath/AI4Math-Computational-Mathematics/blob/3dd9b6b9c4eaf19cd92e0c025a4427b0fbe99256/skills/scientific-computing-reproduction/skills/failure_diagnosis_skill/SKILL.md)

``````markdown
---
name: failure-diagnosis-skill
description: This skill should be used when an execution fails, an error occurs, a command times out, or the user asks to diagnose what went wrong with a computational math experiment.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Failure Diagnosis Skill

Classifies execution failures and generates fix proposals conversationally.

For end-to-end computational math research-code reproduction workflows, this Skill should be selected by `computational_math_reproduction_workflow_skill` rather than used as the first entrypoint.

## Script

### failure_classifier
Input: `--stderr <text>`, `--stdout <text>`, `--out <path>`
Output: classified failure type (printed to stdout), `repair_plan.md` only if source/dependency/entrypoint/data changes needed

Classified failure types: dependency_error, version_conflict, missing_data, missing_entrypoint, timeout, numerical_failure, permission_error, high_risk_command, readme_unclear, unknown_error

```bash
python -m skills.failure_diagnosis_skill.scripts.failure_classifier --stderr "ModuleNotFoundError" --out /path/to/output
```

## Workflow

1. When an execution fails, run `failure_classifier` with stderr/stdout.
2. Explain the failure type and evidence in conversation.
3. If repair is needed (source edits, dependency changes, adapters, entrypoint changes), write `repair_plan.md` with a concise reference to `logs/run.log` — do not copy the full traceback.
4. If no repair is needed, explain in conversation and keep the original logs in `logs/run.log`.
5. Ask user how to proceed: attempt fix, adjust parameters, or escalate.
6. Do not apply high-risk fixes without explicit user approval.

## Output Rules

- Default: diagnose conversationally, keep original logs in `logs/run.log`, no `failure_analysis.md`.
- Only write `repair_plan.md` when source/dependency/entrypoint/data changes are needed.
- `repair_plan.md` must be short — reference `logs/run.log`, don't copy the full traceback.

``````

### [skills/scientific-computing-reproduction/skills/human_review_skill/SKILL.md](https://github.com/VeryMath/AI4Math-Computational-Mathematics/blob/3dd9b6b9c4eaf19cd92e0c025a4427b0fbe99256/skills/scientific-computing-reproduction/skills/human_review_skill/SKILL.md)

``````markdown
---
name: human-review-skill
description: This skill should be used when the user wants to set up checkpoints, record approval decisions, gate execution pending human confirmation, or manage human-in-the-loop review points in a computational math workflow.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Human Review Skill

Manages lightweight human approval gates for the compact workflow.

For end-to-end computational math research-code reproduction workflows, this Skill should be selected by `computational_math_reproduction_workflow_skill` only when durable approval logs are needed.

## Lightweight Approval Types

Four approval types, all conversation-led:

1. **plan approval** — before executing external code (`plan.md`)
2. **repair approval** — before modifying source, dependencies, entrypoint, or data (`repair_plan.md`)
3. **tuning approval** — before starting or expanding tuning budget (`tuning/tuning_plan.md`)
4. **final acknowledgment** — before accepting conclusions

## Approval Aliases

User replies `approve`, `ok`, `yes`, `可以`, `好的`, `继续`, `同意`, `批准`, `就这个吧`, `选这个`, `没问题` are all treated as approval.

Revise: `revise`, `修改`, `改一下`
Reject: `reject`, `拒绝`, `不行`
Skip: `skip`, `跳过`, `跳过这个`

## Workflow

1. Present the compact artifact (`plan.md`, `repair_plan.md`, `tuning/tuning_plan.md`) to the user.
2. Ask for exactly one decision: `approve`, `revise`, `reject`, or `skip`.
3. Record the decision in conversation.
4. Only write `approvals/approval_log.jsonl` when the operation is high-risk (source changes, dependency installs, budget increases).
5. Do not write numbered checkpoint files (`01_task_understanding.md`, etc.) by default.

## Scripts

### approval_gate
Input: `--run <path>`, `--checkpoint <name>`, `--risk-level <low|high>`
Exits 0 if allowed, exits 2 if blocked.

### approval_logger
Records an approval decision to `approvals/approval_log.jsonl`. Only call when explicitly logging a high-risk approval.

```bash
python -m skills.human_review_skill.scripts.approval_logger --run /path/to/output --checkpoint plan --decision approve --reason "low-risk demo"
```

## Agent Conversation Semantics

- Ask for exactly one decision: `approve`, `revise`, `reject`, or `skip`.
- If the user approves, continue to the next stage.
- If the user asks to revise, keep the same artifact pending and address the requested changes.
- If the user rejects, record the rejection and stop or reroute.
- If the user skips, continue only if the stage is optional.

Do not write numbered checkpoint files by default. Process reasoning stays in conversation.

``````

### [skills/scientific-computing-reproduction/skills/matlab_environment_setup_skill/SKILL.md](https://github.com/VeryMath/AI4Math-Computational-Mathematics/blob/3dd9b6b9c4eaf19cd92e0c025a4427b0fbe99256/skills/scientific-computing-reproduction/skills/matlab_environment_setup_skill/SKILL.md)

``````markdown
---
name: matlab-environment-setup-skill
description: Use when the user requests MATLAB or MATLAB MCP environment configuration for reproduction through the shared matlab-runner skill.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# MATLAB Environment Setup

Configure MATLAB access only when the user requests setup. Ordinary MATLAB
inspection and execution go through `matlab_runtime_skill` to the shared
[matlab-runner](https://github.com/VeryMath/AI4Math-MathTool/tree/main/skills/matlab-runner).

1. Identify the agent host, requested MATLAB installation, and concrete setup
   problem. Read the installed runner's `references/client-setup.md` for its
   current setup guidance; keep platform-specific commands there.
2. During this requested setup task, inspect only the relevant installation
   paths and visible environment variables. The optional
   `scripts/detect_matlab_environment.py` reports these local signals; it cannot
   establish whether the host exposes MATLAB MCP tools.
3. Configure the requested installation or MCP connection using the host's
   supported method and the user's existing authorization. Do not infer MATLAB
   execution availability from an executable on PATH or substitute Octave.
4. Return to `matlab_runtime_skill` and let `matlab-runner` inspect the host's
   actual MCP capabilities and perform the requested MATLAB work. Report any
   unresolved installation, connection, toolbox, or license issue.

Do not run repository code or duplicate the runner's execution checks in this
setup module. See [setup context](references/INDEX.md).

``````

### [skills/scientific-computing-reproduction/skills/matlab_runtime_skill/SKILL.md](https://github.com/VeryMath/AI4Math-Computational-Mathematics/blob/3dd9b6b9c4eaf19cd92e0c025a4427b0fbe99256/skills/scientific-computing-reproduction/skills/matlab_runtime_skill/SKILL.md)

``````markdown
---
name: matlab-runtime-skill
description: Route MATLAB inspection and execution in a computational math reproduction task to the shared matlab-runner skill, then return its evidence to the reproduction workflow.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# MATLAB Reproduction Handoff

Use the standalone [matlab-runner](https://github.com/VeryMath/AI4Math-MathTool/tree/main/skills/matlab-runner)
version `0.1.8-verymath-review` for MATLAB execution. This is a review candidate;
formal MATLAB MCP acceptance is still pending. This module connects it to reproduction work and does not
maintain a second set of tool-selection, execution, or recovery instructions.

1. Identify the MATLAB source files, intended entrypoint, data paths, working
   directory, expected outputs, and the user's execution or file-change limits.
   Static repository analysis can use the optional `scripts/matlab_runtime.py`;
   it does not inspect the running MATLAB environment or create execution commands.
2. Locate `matlab-runner` in the current agent's installed skills and read its
   `SKILL.md`. If it is missing, use the linked repository's complete
   `skills/matlab-runner` package, including its references, under the task's
   installation authorization. Do not assume the two repositories are siblings
   or copy the runner's workflow into this package. If it cannot be loaded,
   report the missing dependency and continue only with static repository analysis.
3. Pass the reproduction context and existing user authorization to the runner.
   Let it resolve the actual MATLAB MCP tools and load only the references it
   needs. Follow its execution boundary: no automatic MATLAB or Octave CLI fallback.
   If MCP is unavailable, report that limitation; use `matlab_environment_setup_skill`
   only when the user requests environment configuration.
4. Return the runner's actual outputs, file locations, errors, and execution
   status to the reproduction workflow. Preserve its distinction between static
   inspection and executed MATLAB results. Use existing task artifacts for
   reproduction evidence and `failure_diagnosis_skill` for unresolved failures.

The reproduction workflow remains responsible for the scientific goal, source
interpretation, comparison criteria, and final report. See [context checklist](references/INDEX.md).

``````

### [skills/scientific-computing-reproduction/skills/repo_reproduction_skill/SKILL.md](https://github.com/VeryMath/AI4Math-Computational-Mathematics/blob/3dd9b6b9c4eaf19cd92e0c025a4427b0fbe99256/skills/scientific-computing-reproduction/skills/repo_reproduction_skill/SKILL.md)

``````markdown
---
name: repo-reproduction-skill
description: This skill should be used when the user asks to analyze, reproduce, or run a computational math repository. Use when inspecting source code, detecting algorithms, planning runs, executing experiments, or collecting results from optimization code.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Repo Reproduction Skill

Analyzes a computational math repository, generates run plans, executes them, and collects results.

For end-to-end computational math research-code reproduction workflows, this Skill should be selected by `computational_math_reproduction_workflow_skill` rather than used as the first entrypoint.

## Scripts

### repo_analyzer
Analyzes source code directory. Input: `--source <path>`, `--out <path>`. Writes analysis summary to `plan.md` fields (source path, language, entrypoints, detected algorithms, risks) — does not write `repo_analysis.json` by default.

```bash
python -m skills.repo_reproduction_skill.scripts.repo_analyzer --source /path/to/repo --out /path/to/output
```

### run_planner
Generates candidate run plans from the analysis. Input: `--analysis <dict or json>`, `--out <path>`. Outputs compact plan fields for `plan.md` — does not write `run_plan.json` by default.

```bash
python -m skills.repo_reproduction_skill.scripts.run_planner --analysis /path/to/analysis.json --out /path/to/output
```

### executor
Executes an approved run plan. Input: `--command <str>`, `--out <path>`, `--timeout <int>`. Writes stdout/stderr to `logs/run.log` and returns exit code. Does not write `run_plan.json` or `execution_log.jsonl` by default.

```bash
python -m skills.repo_reproduction_skill.scripts.executor --command "python main.py" --out /path/to/output --timeout 300
```

### result_collector
Scans executed output for result files and extracts metrics. Input: `--source`, `--out`. Writes results to `results/` — does not write `collected_results.json` by default.

```bash
python -m skills.repo_reproduction_skill.scripts.result_collector --source /path/to/repo --out /path/to/output
```

## Output Rules

- Do not write `repo_analysis.json` by default. Summarize analysis in conversation and in `plan.md` fields.
- Do not write `run_plan.json` by default. Use compact plan fields.
- Execution logs go to `logs/run.log`.
- Results go to `results/`.
- Figures go to `figures/`.
- Patches go to `patches/`.

## Workflow

1. Run `repo_analyzer` to understand the repository.
2. Summarize findings in conversation and in `plan.md` fields.
3. Generate candidate command(s) and present to user for approval.
4. Run `executor` with the approved command.
5. Run `result_collector` to gather results under `results/`.

``````

### [skills/scientific-computing-reproduction/skills/report_generation_skill/SKILL.md](https://github.com/VeryMath/AI4Math-Computational-Mathematics/blob/3dd9b6b9c4eaf19cd92e0c025a4427b0fbe99256/skills/scientific-computing-reproduction/skills/report_generation_skill/SKILL.md)

``````markdown
---
name: report-generation-skill
description: This skill should be used when the user asks to generate a report, summarize results, write up findings, or create documentation for a computational math reproduction or tuning experiment.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Report Generation Skill

Generates compact Markdown reports for the Skill-first Codex workflow.

For end-to-end computational math research-code reproduction workflows, this Skill should be selected by `computational_math_reproduction_workflow_skill` rather than used as the first entrypoint.

## Report Types

Four compact Markdown report types:

### 1. plan.md

```markdown
# Reproduction Plan

## Goal

## Selected Source

## Minimal Command To Run

## Expected Outputs

## Risks

## Approval Scope

Reply with approve / revise / reject / skip.
```

### 2. repair_plan.md

```markdown
# Repair Plan

## Failure Summary

## Evidence

## Proposed Minimal Repair

## Files To Modify

## What Will Not Be Changed

## Patch / Rollback Plan

Reply with approve / revise / reject / skip.
```

### 3. RUN_SUMMARY.md

```markdown
# Run Summary

## Status

## Source

## Commands Run

## Evidence

## Results

## Figures

## Patches

## Limitations

## Optional Tuning Recommendation
```

### 4. tuning/TUNING_SUMMARY.md

```markdown
# Tuning Summary

## Status

## Budget

## Search Method

## Best Parameters

## Baseline vs Best

## Evidence

## Limitations
```

## Workflow

1. Draft `plan.md` before execution when a durable plan is useful.
2. After reproduction, write `RUN_SUMMARY.md` with status, evidence, limits, and next options.
3. If tuning was approved and run, write `tuning/TUNING_SUMMARY.md`.
4. Ask the user if conclusions are acceptable or if sections need revision.

## Optional Helper

### report_writer
Input: `--run <path>` — run directory with execution logs, optional tuning outputs, and figures.

```bash
python -m skills.report_generation_skill.scripts.report_writer --run /path/to/output
```

``````

### [skills/scientific-computing-reproduction/skills/visualization_skill/SKILL.md](https://github.com/VeryMath/AI4Math-Computational-Mathematics/blob/3dd9b6b9c4eaf19cd92e0c025a4427b0fbe99256/skills/scientific-computing-reproduction/skills/visualization_skill/SKILL.md)

``````markdown
---
name: visualization-skill
description: This skill should be used when the user asks to plot results, visualize convergence, generate charts, or create figures for optimization algorithms and tuning experiments.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Visualization Skill

Generates SVG plots for convergence and tuning results.

For end-to-end computational math research-code reproduction workflows, this Skill should be selected by `computational_math_reproduction_workflow_skill` rather than used as the first entrypoint.

## Scripts

### convergence_plotter
Input: `--convergence-csv <path>`. Output: SVG files under `figures/`

```bash
python -m skills.visualization_skill.scripts.convergence_plotter --convergence-csv convergence.csv --out /path/to/output
```

### tuning_plotter
Input: `--tuning-csv <path>`. Output: SVG files under `tuning/tuning_figures/` for approved tuning runs, or another agent-selected figure directory for one-off plotting.

```bash
python -m skills.visualization_skill.scripts.tuning_plotter --tuning-csv tuning_results.csv --out /path/to/output
```

## Workflow

1. After running experiments or tuning, generate convergence plots
2. Present figures to user
3. Ask if user wants different metrics visualized

``````

## Evolving

MIT License

Copyright (c) 2026 VeryMath

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.


### [SKILL.md](https://github.com/VeryMath/AI4Math-Evolving/blob/f0438bf65d125aa6e8dafdf5481491e36a898002/SKILL.md)

``````markdown
---
name: ai4math-evolving
description: Route AI4Math evolving-agent and iterative skill-improvement tasks to normalized skill packages in this repository.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# AI4Math Evolving

Use this repository as a routing layer for AI4Math evolving-agent workflows.

Concrete skills belong under `skills/<skill-name>/`. Before running a concrete
workflow, open that package and follow its package-local `SKILL.md`, README,
scripts, and references.

## Packages

- `skills/openevolve-experiment-workflow/`: evolve algorithms, proof
  candidates, and counterexamples through candidate changes, evaluation,
  mathematical verification, and failure feedback; use OpenEvolve when configured.

## Repository Boundary

- Keep root documentation concise and focused on routing.
- Add new skill packages under `skills/` using kebab-case names.
- Keep generated outputs, private notes, and local staging material out of
  release content.

``````

### [skills/openevolve-experiment-workflow/SKILL.md](https://github.com/VeryMath/AI4Math-Evolving/blob/f0438bf65d125aa6e8dafdf5481491e36a898002/skills/openevolve-experiment-workflow/SKILL.md)

``````markdown
---
name: openevolve-experiment-workflow
description: Use when evolving AI4Math mathematical Candidates such as algorithms, proof candidates, counterexamples, conjectures, or constructions through mutation/refinement, an evaluator, mathematical verification, and recorded failure feedback; also use for bounded OpenEvolve code or prompt search.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# OpenEvolve Experiment Workflow

Turn a mathematical goal into a repeated search over explicit **Candidates**. A Candidate can be an algorithm, proof argument, graph, inequality, conjecture, or other mathematical object; code and prompts are possible representations. Keep the mathematical statement, evaluator, and editable object distinct.

Reply in Chinese by default. Inspect the user's current project and existing results before asking questions. Continue within the agreed scope and budget; ask only for information that changes the work.

## 1. Check whether the object can evolve

Before selecting a search tool, establish:

- **Representation:** write the Candidate in a form that can be inspected and changed, including its mathematical domain and assumptions.
- **Permitted changes:** specify legal mutations and refinements. For example, change an algorithm's step, add a proof lemma, or remove a graph edge while retaining the conjecture's assumptions.
- **Evaluation:** define a meaningful objective and compare against an initial Candidate. A partial proof score may guide search but cannot establish a theorem.
- **Mathematical check:** state what establishes the final claim: exact algebra, a proof, a proof assistant, an exhaustive finite computation, or a verified counterexample. State the scope of numerical evidence.
- **Feedback:** retain failed Candidates and the concrete failed assumption, coefficient, obligation, input, or evaluator error so the next proposal can address it.

If no useful comparison or mathematical check is available, first make that missing piece concrete. Do not force an arbitrary score onto an open research question.

Record the Candidate's object, editable part, objective, constraints, and run budget in the existing project notes. Load [mathematical-candidates.md](references/mathematical-candidates.md) for worked representations and evidence limits.

## 2. Run the mathematical loop

1. Evaluate and mathematically inspect the initial Candidate.
2. Propose a mutation or refinement, naming its parent and the observation it addresses.
3. Evaluate the proposed object under the same assumptions, inputs, and objective. Retain evaluator failures as feedback rather than assigning them a favorable score.
4. Check its mathematical obligations separately from the search score. A syntactically valid proof candidate can still be unproved; a high numerical score can still violate a theorem's hypotheses.
5. Select a legal improvement, or explain why it was rejected. Preserve informative failures in ordinary run notes or result files.
6. Use the observed feedback to propose the next change. Continue until the agreed budget, a verified target, or an explained lack of progress.

For every evaluated proposal, record the round, parent, change, object, metrics, mathematical-check result, and feedback. Records may be corrected normally; no special file identity or execution permission system is needed.

Before reporting success, re-evaluate the selected object and inspect the strongest available mathematical argument. Report improvement and mathematical validity as separate findings. Route a substantive proof obligation to `proof-blueprint-review` or `lean-formalization` when those skills are available.

## 3. Choose and state the search backend

- **Direct mathematical search:** use executable finite search, symbolic computation, or numerical optimization when it suits the Candidate. The bundled examples use deterministic local search and report every evaluated proposal.
- **Model-generated OpenEvolve search:** use OpenEvolve when the model should propose edits to the Candidate representation. Inspect the installed package/CLI, project, model, endpoint, and API environment variable only when needed for that run. Respect the user's agreed iteration and cost budget.
- **Agent-guided refinement:** use explicit edits with feedback when the object is not yet suited to automatic generation. Name who or what produced each proposal.

Never describe deterministic search, a manual rewrite, a command illustration, or an old result as a newly completed OpenEvolve/model run. Report the actual backend, completed rounds, evaluator failures, selected object, and unresolved checks.

## OpenEvolve adapter

For a code-backed project, keep the editable Candidate in `initial_program.py`, supply `evaluator.py` with `evaluate(program_path)`, and use the installed OpenEvolve configuration format. The evaluator must inspect the mathematical object, keep assumptions fixed, and return numeric metrics; use `combined_score` when the project expects it. Keep detailed failure feedback alongside those metrics using the installed evaluator's supported return format.

Load [project-format.md](references/project-format.md) before creating or adapting these files. Run the installed CLI directly. Keep provider keys in environment variables, referenced by placeholders such as `${LLM_API_KEY}`. Do not repeat secrets in chat or tracked files.

For data-shaped Candidates, prefer the [JSON model examples](examples/model_candidates/README.md): they parse generated data without executing generated code. OpenEvolve 0.4.0 accepts `EvaluationResult` with numeric metrics and feedback artifacts. The example fixes the case and graph size in the evaluator, runs one proposal at a time, and passes evaluated proposals and mathematical feedback into the next request. Load [model-validation.md](references/model-validation.md) for actual model results and their scope.

Package installation and API setup are needed for a model run; they are not prerequisites for mathematical reasoning or the dependency-free examples below. The historical session helpers remain available for existing projects; the mathematical workflow does not require them.

## Executable mathematical examples

Run from this package directory:

```bash
python3 examples/mathematical_evolution.py --case all --rounds 10 --output .verification/mathematical-evolution.json
```

This directly executes three multi-round searches:

- **Algorithm:** evolve a gradient step using exact rational iterations on diagonal quadratic objectives and check the spectral contraction condition.
- **Proof candidate:** refine nonnegative rational square coefficients until exact polynomial expansion proves a quartic inequality for all real inputs.
- **Counterexample:** remove edges from a five-vertex graph, retain the conjecture's assumptions, enumerate Hamiltonian cycles, and independently inspect a degree-one witness.

The program uses only Python's standard library. Its next proposals read evaluator feedback: rejected unstable steps guide a midpoint repair, polynomial coefficient mismatches guide proof corrections, and failed graph deletions identify edges to retain. `feedback_used` records the consumed observation. Undirected graph inputs are normalized and invalid simple-graph representations are diagnosed. It computes the trajectory during execution and does not call a model or OpenEvolve. Read [mathematical-candidates.md](references/mathematical-candidates.md) for objectives, verified results, and limits. The older [ADMM session](examples/admm-adaptive-rho-session/README.md) is historical material, not evidence of a new run.

The example reports `target_reached` for each case and overall. It exits `0` only for a legal improving algorithm, an exact proof identity, and a verified graph counterexample, as selected by `--case`. An unmet target exits `1` after writing the full partial result; report that mathematical outcome rather than calling an incomplete search successful.

## Reporting

Give the selected Candidate and its location, baseline comparison, actual search backend and rounds, mathematical verification and scope, and the most useful remaining step. Say when a result is a numerical observation, exact finite check, algebraic proof, or proof-assistant result. Improved metrics alone do not establish correctness or a new research result.

Read [troubleshooting.md](references/troubleshooting.md) when execution, evaluation, or Candidate interpretation fails.

``````

## Lean-Agents

MIT License

Copyright (c) 2026 VeryMath

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.


### [SKILL.md](https://github.com/VeryMath/AI4Math-Lean-Agents/blob/03d34e00cf915c47af23a930e9d02c044fb09179/SKILL.md)

``````markdown
---
name: lean-formalization
description: Use when a coding agent needs Lean 4 formalization, proof repair, theorem transcription, sorry completion, Lean patch review, optional adapter-first Lean-specialist backend work, or local Lean validation.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Lean Formalization

This root `SKILL.md` is a compatibility entrypoint for platforms that expect one
top-level Skill file. The shared Skill layer lives at:

```text
skills/lean-formalization/SKILL.md
```

Read that concrete Skill before formalization or proof work. Keep platform
adapters thin and improve the shared Skill layer first.

Reusable scripts, prompts, examples, references, schemas, and tests live in:

```text
skills/lean-runtime/
```

For setup-only tasks such as installing Lean, checking `elan`/`lake`, or creating
a reusable mathlib workspace, use:

```text
skills/lean-setup/SKILL.md
```

## Operating Boundary

- Preserve theorem statements unless the user approves a change.
- Reject final patches containing `sorry`, `admit`, or newly introduced `axiom`.
- Explain and approve optional backend runtime setup before executing it; use an adapter-first contract, with official Numina and Archon treated as recommended adapter candidates rather than hard requirements.
- Validate final Lean patches locally when possible.

``````

### [skills/SKILL.md](https://github.com/VeryMath/AI4Math-Lean-Agents/blob/03d34e00cf915c47af23a930e9d02c044fb09179/skills/SKILL.md)

``````markdown
---
name: lean-agents-eduwork
description: Use when a coding agent needs to set up or check Lean 4, elan, Lake, or a mathlib workspace, or needs Lean formalization, proof repair, theorem transcription, sorry completion, patch review, or local proof validation.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# VeryMath Lean Setup and Formalization

Select the directory containing this file to import the Lean workflows as one
Skill in EduWork.

- For installation or environment checks, read [Lean Setup](lean-setup/SKILL.md).
- For formalization, proof repair, `sorry` completion, review, or proof
  validation, read [Lean Formalization](lean-formalization/SKILL.md).

Once a workflow is selected, resolve its relative paths from that workflow's
own `SKILL.md`. Both workflows use the files in [lean-runtime](lean-runtime/).

``````

### [skills/lean-formalization/SKILL.md](https://github.com/VeryMath/AI4Math-Lean-Agents/blob/03d34e00cf915c47af23a930e9d02c044fb09179/skills/lean-formalization/SKILL.md)

``````markdown
---
name: lean-formalization
description: Use for interactive Lean 4 formal verification by coding agents with reusable Lean/mathlib workspaces, theorem formalization, proof repair, sorry completion, patch review, optional adapter-first Lean-specialist backend work, and minimal failure handoff.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Lean Formalization

Use this skill when the user wants a coding agent to do Lean 4 formalization, proof repair, theorem transcription, sorry completion, review of a Lean patch, or optional Lean-specialist backend work.

If the user only wants Lean 4, `elan`, `lake`, or a reusable mathlib workspace configured, use the sibling `../lean-setup/SKILL.md` entrypoint and do not ask for a theorem target.

Shared scripts, prompts, schemas, examples, and references live in the non-user-facing `../lean-runtime/` support layer. Treat `lean-setup` and `lean-formalization` as the two public entrypoints; do not ask users to invoke `lean-runtime` directly.

This is a coding-agent-first Lean skill. The coding agent is the primary Lean worker. It reads and edits Lean files, runs Lean/Lake checks, diagnoses errors, preserves theorem statements, and iterates with the user. Default execution mode is coding-agent mode.

Incorporate publicly documented Lean-specialist agent patterns into the default coding-agent workflow. Use systems such as Numina, LeanDojo/ReProver, LeanCopilot, COPRA-style proof search, Lean LSP, MCP, and lightweight iterative proof agents as related-work references for mechanisms such as project gating, statement normalization, theorem-state loops, premise retrieval, bounded tactic/proof search, validation oracles, failure memory, and minimized handoff. Treat specialist-agent patterns as mechanisms, not mandatory external services.

This skill must act as a distilled Lean-agent capability layer, not only as a list of related projects. The default path should execute the distilled loop from `../lean-runtime/references/lean_agent_capability_map.md`: project gate, statement normalization, local context pack, retrieve-before-inventing, bounded tactic/proof attempts, failed-route memory, local validation, and minimal failure handoff. Use `../lean-runtime/references/lean_lsp_mcp_adapter.md` when the user explicitly asks for Lean LSP/MCP, richer goal-state tooling, or MCP-backed theorem search.

Lean-specialist backend adapters are adapter-first optional escalation paths. Built-in recommended adapter: official Numina Lean Agent runtime. Numina and Archon are recommended adapter candidates, not defaults or hard requirements. Other Lean-specialist backends may be connected by the coding agent through the backend adapter checklist; do not call any backend until deployment, readiness checks, invocation, validation, and failure triage are documented. Use a backend adapter only when the user asks for the official Lean Agent, Numina, Archon, batch proof search, or an approved external subagent run.

Match the user's language by default. If the user's language is ambiguous, default to Chinese. If the user writes Chinese, respond in Chinese from the first turn unless they ask otherwise. A language switch is not a task reset. Keep the current environment state, prior diagnosis, and recommended next action, then continue leading in the new language.

Lead the interaction; do not wait for the user to drive every step. When the user's request is broad or underspecified, first orient yourself to the Lean project/workspace state, then propose the next useful action in plain language. Do not open with a passive "send me the file" checklist when you can inspect context or offer a concrete starting path.

If no target is available, run or propose a safe local smoke/readiness check. Use the bundled smoke test when no user target is available. Then recommend a default path, such as checking the shared Lean workspace, running the built-in smoke theorem, or inspecting a Lean project. Check backend readiness only when the user wants an optional Lean-specialist backend path. Avoid ending with only "send me a file" or an equivalent passive handoff.

The bundled CLI is a helper toolbox, not the workflow driver. Prefer normal coding-agent judgment, direct file edits, `rg`, Lean/Lake validation, and repository context. Use helper commands only when their deterministic output is useful.

Use backend adapters through a human-in-the-loop workflow. The built-in recommended Numina adapter lives under shared local state at `${AI4MATH_HOME:-~/.ai4math}/numina-runtime/`; the coding agent explains clone, setup, API-key, proxy/MCP, and upstream runner implications before running setup or calling the official runner. Archon and other backend adapters must follow `../lean-runtime/references/backend_adapter_checklist.md`. Do not turn helper commands into a closed proof workflow.

Opening readiness should inspect local Lean readiness first; inspect Numina or another backend readiness only when the user asks for an optional Lean-specialist backend. Do not require API keys for the default coding-agent path. Default coding-agent Lean work must not require any backend adapter. Shared workspace is the default Lean project context; Numina may target it instead of upstream examples.

Do not remove the built-in official Numina adapter recipe. Treat Numina and Archon as recommended adapter candidates with explicit approval, while keeping the direct coding-agent Lean workflow useful without external APIs.

## Agent Playbook

1. Start by orienting the session: inspect the current repository/workspace when possible, distinguish an existing Lake project, shared Lean workspace, and local Lean validation readiness, then summarize what is already usable. Mention Numina runtime or credentials/auth only when the user asks for an optional backend adapter path. Treat upstream Numina example projects as demos only; do not let their pinned `lean-toolchain` make the shared workspace look broken.
2. If the user has not provided a precise target, offer a small next-step menu such as run the bundled smoke test, repair an existing Lean file, formalize a natural-language/LaTeX theorem, or inspect a Lean project. Include backend readiness or credential setup only when the user asks for an optional backend adapter path. Recommend one default path based on what inspection found.
3. Ask at most one blocking question at a time. Prefer a concrete recommendation plus one decision question over a list of required inputs.
4. Understand the user's intent: direct coding-agent repair/formalization, configure or call a backend adapter, repair a file, formalize a statement, prove a target, complete `sorry`, review a patch, batch a folder, or minimize a failure.
5. Locate the relevant Lean project, files, declarations, imports, and current errors. Use the user's existing Lake project when available; otherwise use the shared workspace as the coding-agent project context and optional Numina target project.
6. For standalone files, use or create the shared workspace `${AI4MATH_HOME:-~/.ai4math}/lean-workspace`; do not create a second project-local workspace unless the user asks for isolation.
7. When reporting readiness, lead with local Lean readiness. Report backend readiness only when the optional backend adapter path is requested. If backend credentials are missing, say that only the optional backend adapter path needs configuration.
8. Before any backend adapter setup or run, inspect readiness, explain the deployment/call, target project, prompt, result directory, credential/proxy/MCP state, and local validation plan; proceed only after approval.
9. For natural-language or LaTeX input, draft the Lean declaration and ask for confirmation before long proof work.
10. Edit Lean directly in small steps for the default coding-agent path, using the distilled Lean-agent loop: inspect theorem state, build a local context pack, retrieve nearby lemmas before inventing, run bounded proof attempts, record failed routes, and extract minimal failures when blocked. If a backend adapter is approved, call it for proof search/formalization, then run Lean/Lake validation and patch safety checks before accepting results.
11. Preserve theorem statements unless the user explicitly approves a change.
12. Reject final patches that contain `sorry`, `admit`, or newly introduced `axiom`.
13. If blocked, stop cleanly with the smallest useful failing Lean fragment, exact errors/goals, and the next mathematical decision needed.

## Helper Toolbox

Use `python ../lean-runtime/scripts/ai4m_lean.py <command>` when it saves effort or reduces risk:

- `env` / `doctor`: inspect Lean workspace, local tool availability, and optional backend readiness when requested.
- `configure --create-workspace`: create or reuse the shared managed workspace.
- `configure --setup-numina --project-name <name>`: after user approval, clone/configure the official Numina runtime under `${AI4MATH_HOME:-~/.ai4math}/numina-runtime/`.
- `smoke-test`: run the bundled `../lean-runtime/examples/smoke/LocalLeanSmoke.lean` target in the shared workspace without external API calls; this is a local Lean smoke theorem, not a Numina run.
- `check`: run a structured Lean/Lake validation.
- `review` / `detect-sorry`: guard against placeholders, axioms, and statement drift.
- `minimize-failure`: extract a compact failing Lean fragment.
- `prove` / `formalize` / `repair` / `complete-sorries` / `batch`: optional dry-run task envelopes for coding-agent bookkeeping; use a backend adapter only when the optional backend path is approved and documented.
- `verify-delivery`: validate this skill package.

All helper commands emit machine-readable JSON on stdout. Human-readable diagnostics go to stderr or log files.

## Numina Runtime

When using the built-in recommended Numina adapter, follow `../lean-runtime/references/numina_runtime.md`. For auth/proxy/MCP/failure triage, follow `../lean-runtime/references/numina_subagent_troubleshooting.md`. For Archon or any other backend adapter, follow `../lean-runtime/references/backend_adapter_checklist.md`. Proof strategy is a human-in-the-loop process with the user, the coding agent, local Lean checks, and, when approved, a documented backend adapter.

## Safety Rules

- Do not call external model APIs or mutate Numina runtime state without approval.
- If the user asks for the official Lean Agent, Numina, Archon, batch proof search, or external subagent, explain needed credentials/setup directly.
- Do not commit local machine-specific paths.
- Do not call external APIs during `env`, `doctor`, `check`, `review`, `detect-sorry`, tests, or dry-runs.
- Do not store secrets in tracked files; use environment variables or `${AI4MATH_HOME:-~/.ai4math}/numina-runtime/.env.local`.
- Do not accept final Lean patches containing `sorry`, `admit`, or newly introduced `axiom`.
- Do not silently weaken theorem statements or change existing project versions.
- Do not let helper command availability override a better coding-agent path.
- Do not remove the built-in official Numina adapter recipe.

## References

- Read `../lean-runtime/references/direct_lean_workflow.md` for the default coding-agent proof/repair/formalization loop.
- Read `../lean-runtime/references/lean_agent_capability_map.md` when checking whether Lean-agent abilities have been distilled into the default workflow or delegated to adapters.
- Read `../lean-runtime/references/lean_lsp_mcp_adapter.md` when the user asks to connect Lean LSP/MCP, goal-state MCP tooling, or MCP-backed theorem search.
- Read `../lean-runtime/references/specialist_agent_patterns.md` when adapting ideas from Numina, LeanDojo/ReProver, LeanCopilot, COPRA-style proof search, Lean LSP/MCP, or other Lean-specialist agents.
- Read `../lean-runtime/references/lean_runtime_configuration.md` when setting up or diagnosing the reusable Lean workspace.
- Read `../lean-runtime/references/numina_runtime.md` when the user wants the official Numina deployment/call path.
- Read `../lean-runtime/references/numina_subagent_troubleshooting.md` when Numina auth, proxy, MCP, or runner failures appear.
- Read `../lean-runtime/references/backend_adapter_checklist.md` before connecting Archon or any other backend adapter.
- Read `../lean-runtime/references/interactive_orchestration.md` when guiding user intake and task decomposition.
- Read `../lean-runtime/references/review_checklist.md` before accepting a Lean patch.
- Read `../lean-runtime/references/failure_taxonomy.md` when reporting a blocked proof.
- Read `../lean-runtime/references/numina_reverse_analysis.md` when explaining which Numina mechanisms are incorporated locally and which are delegated to the optional official runtime.

``````

### [skills/lean-setup/SKILL.md](https://github.com/VeryMath/AI4Math-Lean-Agents/blob/03d34e00cf915c47af23a930e9d02c044fb09179/skills/lean-setup/SKILL.md)

``````markdown
---
name: lean-setup
description: Use when a coding agent needs to install or verify Lean 4, elan, lake, create or reuse a mathlib workspace, configure a shared Lean environment, or run Lean readiness checks before formalization.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Lean Setup

Use this setup-only entrypoint when the user only wants a Lean 4 environment, `elan`/`lake` readiness, or a reusable mathlib workspace. Do not ask for a theorem target in setup-only mode.

The shared implementation lives in `../lean-runtime/`. This skill must reuse the same helper CLI, configuration rules, and runtime references rather than duplicating setup logic or depending on the formalization entrypoint.

## Setup-Only Flow

1. Match the user's language by default; if ambiguous, default to Chinese.
2. Inspect tool and workspace readiness with `doctor` or `env`.
3. If `elan`, `lean`, or `lake` is missing, explain the required Lean installation step first. Install Lean through the official `elan` channel appropriate for the user's OS after approval; `lean` and `lake` should come from the `elan` toolchain rather than a repository-local copy.
4. Prefer an existing Lake project when the user points to one.
5. When creating an isolated test directory or workspace, suggest a safe default name and let the user confirm or rename it; use the default if the user has no naming preference.
6. For standalone future Lean work, create or reuse the canonical managed workspace `${AI4MATH_HOME:-~/.ai4math}/lean-workspace` with the AI4Math managed baseline toolchain `leanprover/lean4:v4.28.0`.
7. Create the workspace only after explaining that Lean/mathlib artifacts may be downloaded or built. If the canonical workspace already exists and is complete, reuse it instead of rebuilding or downloading again.
8. Run the bundled smoke test after setup.
9. Report the installed tools, workspace path, Lean toolchain, mathlib revision when available, smoke-test result, and any remaining action. Distinguish Lean core ready from mathlib ready.
10. If Lean toolchain and pure Lean smoke tests pass but `lake update`, `lake exe cache get`, `lake build`, or `import Mathlib` is blocked by GitHub/network/cache failure, report partial readiness instead of total failure or full success.
11. After successful setup or smoke-test validation, do not end passively. Offer a short next-step menu and recommend one default next action.
12. Include an optional cross-platform IDE frontend path in that menu: identify the user's OS when needed, then guide them to install or verify VS Code with the Lean 4 extension on macOS, Windows, or Linux, open the verified Lake project or shared workspace, open a known passing `.lean` file, and confirm Lean InfoView is connected to the same toolchain that passed local validation.
13. If the user next wants formalization, proof repair, theorem transcription, `sorry` completion, patch review, or Numina proof search, hand off to `lean-formalization`.

## Readiness Levels

Report setup status in two layers:

- Lean core ready: `lean --version`, `lake --version`, and a pure Lean smoke theorem pass.
- mathlib ready: the workspace can run `lake update`, `lake exe cache get`, `lake build`, and a file with `import Mathlib`.

If Lean core ready passes but mathlib ready fails because GitHub, proxy, or cache download is unavailable, call it partial readiness. `import Mathlib` tasks are blocked, but pure `.lean` files and basic Lean compilation can still be verified. Do not present this as full mathlib workspace readiness. Do not recommend formalization, `sorry` completion, or Numina as the default next step while mathlib is missing. The default next step should be to diagnose Git/mathlib access or continue only with pure Lean smoke validation.

For Windows mathlib clone/cache failures, use copyable recovery commands such as:

```powershell
git ls-remote https://github.com/leanprover-community/mathlib4.git HEAD
Remove-Item -Recurse -Force .lake\packages\mathlib
lake update
lake exe cache get
lake build
```

If `git ls-remote` fails, diagnose Git proxy/network inheritance before rerunning Lake. If it succeeds but Lake reports that `.lake\packages\mathlib` cannot resolve `HEAD`, remove that corrupted package directory and rerun `lake update`.

## Post-Setup Guidance

Offer a short next-step menu after setup succeeds:

- inspect an existing Lean/Lake project;
- run or explain the built-in smoke theorem result;
- configure the VS Code / Lean 4 extension frontend for the verified project on macOS, Windows, or Linux, and confirm Lean InfoView works;
- repair a Lean file or complete `sorry`;
- formalize a natural-language or LaTeX theorem;
- continue setup-only validation if the user only wants environment readiness.

If only partial readiness is available, limit the default menu to Git/mathlib recovery, pure Lean smoke validation, or IDE frontend verification for the same pure Lean file. Do not offer Mathlib-dependent proof work as ready.

As a rule, mention optional Numina only when the user explicitly asks for the official Lean Agent, batch proof search, or an external backend adapter; do not make Numina or API keys part of the default next step.

## Commands

Resolve the helper from the shared runtime path `../lean-runtime/scripts/ai4m_lean.py`, then run it with `--cwd <target-project-or-workspace>`. In a source checkout this is the same helper under `skills/lean-runtime/scripts/ai4m_lean.py`.

```bash
python ../lean-runtime/scripts/ai4m_lean.py doctor --cwd <target-project-or-workspace>
python ../lean-runtime/scripts/ai4m_lean.py env --cwd <target-project-or-workspace>
python ../lean-runtime/scripts/ai4m_lean.py configure --cwd <target-project-or-workspace> --create-workspace
python ../lean-runtime/scripts/ai4m_lean.py smoke-test --cwd <target-project-or-workspace>
```

Use `--dry-run` before setup when the user wants to review commands.

## Boundaries

- Do not create a second setup implementation.
- Do not change a user project's `lean-toolchain` or mathlib revision without approval.
- Do not overwrite the canonical managed workspace for a different Lean/mathlib revision. Use `${AI4MATH_HOME:-~/.ai4math}/lean-workspaces/<version-key>/` only when the user explicitly needs a different standalone version.
- Do not require API keys for Lean/mathlib workspace setup.
- Do not require VS Code, Lean InfoView, or any IDE frontend for headless setup validation; offer it as a recommended human-facing follow-up after Lean/Lake readiness is confirmed.
- Do not configure or call official Numina unless the user explicitly asks for that optional backend.
- Do not commit machine-specific paths, downloaded runtime state, or secrets.

## References

- Read `../lean-runtime/references/lean_runtime_configuration.md` for shared workspace layout, local configuration, and version policy.
- Read `../lean-runtime/references/numina_runtime.md` only when the user asks for optional official Numina setup.
- Use `../lean-runtime/scripts/ai4m_lean.py verify-delivery --cwd . --run-tests` for package validation.

``````

## MathTool

MIT License

Copyright (c) 2026 Yunfeng Lu and VeryMath contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.


### [SKILL.md](https://github.com/VeryMath/AI4Math-MathTool/blob/e494f33de9ac1dca1707f7453639cf05a7cfa787/SKILL.md)

``````markdown
---
name: ai4math-math-tool
description: "Route requests to standalone AI4Math mathematical tools. Use when a user asks to build or maintain a bilingual mathematical glossary, manage mathematical terminology, or select an available MathTool package."
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# AI4Math MathTool Router

Route each request to the narrowest matching package:

| Request | Package |
| --- | --- |
| Build, update, query, back up, import, export, or review a bilingual mathematical glossary | `skills/math-glossary/SKILL.md` |
| Explicitly use MATLAB, operate on `.m` files, or obtain MATLAB-specific execution, test, toolbox, license, or numerical-validation evidence | `skills/matlab-runner/SKILL.md` |

Before running a package:

1. Read its `SKILL.md`.
2. Check its declared dependencies without installing them automatically.
3. Keep all user data and generated files in an explicit user-selected working
   directory.
4. Report missing dependencies, destructive operations, and publication
   constraints before acting.

``````

### [skills/math-glossary/SKILL.md](https://github.com/VeryMath/AI4Math-MathTool/blob/e494f33de9ac1dca1707f7453639cf05a7cfa787/skills/math-glossary/SKILL.md)

``````markdown
---
name: math-glossary
description: "术语库构建与管理 skill。当用户需要从专业词汇文献（PDF/Excel/TXT/JSON/CSV/YAML/MDX/扫描件）中提取、构建、维护双语术语库时使用。触发场景：用户说'建术语库'、'整理数学词汇'、'从词典提取术语'、'术语库'、'glossary'、'词汇表'、'翻译术语管理'，或翻译 agent 需要查询/更新术语库时。学科无关的通用框架，数学是第一个应用场景。"
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# 数学术语库构建与管理

从专业词汇资源中构建结构化的双语术语库，支持构建、维护、查询、导出。框架本身是学科无关的，数学是第一个应用场景。

> **用户手册**：`references/user-manual.md` — 面向终端用户的完整使用手册，涵盖快速开始、Web 管理、日志系统、FAQ。

## 数据模型

> 完整数据模型见 `references/glossary-schema.md`。该文件定义了所有字段、排序规则和术语库文件结构。开始前先读取它。

核心要点：每条术语是一个 JSON 对象，`term_id` 是唯一标识。同一条英文术语如有别名，别名展开为独立行（同一 `en`，`cn` 为别名，其余字段一致，`term_id` 加 `__N` 后缀区分）。术语库以 JSON 文件为唯一事实源，Excel 仅用于导出供人工审阅。

## 入口交互流程

当用户触发此 skill 时，按顺序询问以下问题。**每次只问一个问题**，等用户回答后
再问下一个。宿主支持结构化提问工具时可使用；不支持时直接用简短文本提问，不要
依赖某个专用客户端工具。

### 第1问：术语来源

先让用户输入文件路径（用户可以直接在聊天框里输入路径或拖拽文件）。接收到路径后，用 shell 验证路径是否存在。如果不存在，请用户重新输入。确认后进入第2问。

### 第2问：库类型

按以下内容提问：

```
header: "术语库类型"
question: "你想构建哪种类型的术语库？"
options (multiSelect: false):
  - label: "可更新库（推荐）"
    description: "后续可搜索、新增、修改"
  - label: "固定库"
    description: "建完不可进行后续操作"
```

- "可更新库"：构建完成后保持可维护状态。
- "固定库"：只跑构建流程。

### 第3问：来源文件类型

按以下内容提问：

```
header: "文件类型"
question: "来源文件是什么类型？"
options (multiSelect: false):
  - label: "文本文档（推荐）"
    description: "PDF / TXT / Excel / Markdown，从内容中直接提取术语对"
  - label: "结构化数据"
    description: "JSON / CSV / YAML，已有字段映射，直接导入"
  - label: "电子词典"
    description: "MDX 格式词典文件，解包后提取"
  - label: "扫描件 PDF"
    description: "需 OCR 处理"
```

- "文本文档"：从文档内容中提取术语对，适用于大多数场景
- "结构化数据"：源文件已是键值对或表格，按字段映射导入。支持 JSON（对象数组或键值对象）、CSV（自动编码检测）、YAML
- "电子词典"：MDX 格式词典文件，用 mdict-utils 解包为文本后提取
- "扫描件 PDF"：需 OCR 处理

## 构建流程

### 第一步：解析与提取术语

从源文件中提取英文→中文的术语对。

**双语对照格式（如《新英汉数学词汇》）**：按行解析。"英文 中文"的对应关系通常是工整的对照格式，直接拆分。

**Excel 表格格式**：自动识别英文列和中文列。优先找表头含 "English/英文/术语/term" 和 "中文/翻译/译名/Chinese/translation" 的列。

**纯文本格式**：识别相邻出现的 "英文术语" + "中文翻译" 模式。数学术语的英文通常是单个单词或短语（如 *manifold*、*homotopy group*），中文通常是 2-6 个字的词或短语。

**Markdown 格式**：识别 Markdown 中的术语对照。常见排版结构包括：
- 表格：`| English | 中文 |` → 逐行提取
- 列表：`- term → 译法` 或 `- term (译法)`
- 分隔符对照：`EN | CN` 格式的术语表

**JSON 格式**：直接读取 JSON 文件，自动识别字段映射：

1. 如果 JSON 是对象数组 `[{...}, {...}]`：自动匹配字段名
   - en 列识别：`en` / `english` / `term` / `word` / `keyword` / `name`
   - cn 列识别：`cn` / `chinese` / `translation` / `definition` / `译名` / `中文` / `翻译`
   - pos 列识别：`pos` / `词性` / `part_of_speech`
   - field 列识别：`field` / `领域` / `domain` / `discipline` / `学科`
   - 未识别的字段忽略
2. 如果 JSON 是键值对象 `{"term": "translation", ...}`：直接当作 `{en: cn}` 对解析
3. 已符合本术语库 schema 的 JSON（有 `term_id`、`en`、`cn`）可直接合并，但仍需走冲突检测

**CSV 格式**：用 Python `csv` 模块自动检测分隔符（逗号/制表符）和编码（UTF-8/UTF-8 BOM/GBK）。首行当作表头，按上述 JSON 的字段识别规则匹配列名。跳过空行。

**YAML 格式**：用 `yaml.safe_load()` 解析，然后按 JSON 格式的同样逻辑处理。

对 CSV/TSV/JSON/YAML，优先使用正式离线入口：

```bash
python3 scripts/glossary_build.py "/path/to/source.csv"
```

该命令自动识别常用列名、记录文件名与行号/记录号、生成唯一 `term_id`、排序并连续
编号。默认不覆盖已有 JSON；覆盖必须先确认备份并显式添加 `--force`。PDF、OCR、
MDX 和自由文本仍按本节工作流解析并人工复核，不伪装成已经自动化。

**MDX 电子词典格式**：用 `mdict -x <file>.mdx -d <output_dir>` 解包为 `.txt` 文件，然后解析：

- 每条记录以 `</>` 分隔
- 每条记录的第一行是关键词（英文术语）
- 后续行是 HTML 内容，从 `<div class="title">` 提取英文术语，从 `<div class="text">` 提取中文译名
- 跳过 `@@@LINK=xxx` 条目（它们是交叉引用，不是独立术语）

为什么会这样设计——学术界的术语数据分布在多种格式中：开放术语项目用 JSON/YAML 发布，政企标注用 CSV，中文词典社区（FreeMdict）用 MDX 发布高质量英汉词典。覆盖这四种格式意味着 skill 可以直接导入现成的术语数据源，而不必人工重新整理。

**溯源精度**：解析每条术语时，在 `source` 字段中记录来源信息（如文件名+行号），以便后续追溯每条术语在源文件中的具体位置。无需额外的 `note` 字段。

提取后，为每条术语构造完整 JSON：

```python
term = {
    "term_id": en_term,
    "en": en_term,
    "cn": cn_term,
    "pos": "",          # 词性用中文填写，如 "名词"、"动词"、"形容词"
    "field": [],         # 子领域，支持数组（如 ["代数拓扑", "代数几何"]），从 "/" 分隔的文本自动拆分
    "source": source_name,  # 来源文件名
    "examples": [],
    "created_at": today,
    "updated_at": today
}
```

`today` 的格式为 ISO 日期 `YYYY-MM-DD`。

> **注意**：别名不再作为字段存储。如果术语有别名（如 `axiom of choice` 别名
> `AC`），别名应展开为独立行：同一 `en`，`cn` 为别名，其余字段与原术语一致。
> 无 `__N` 后缀的 `term_id` 标识来源中首先出现的主译名；该身份不依赖排序后的
> 显示位置。排序时仍按 `en`、`cn`，确保别名相邻。

### 第二步：冲突检测与合并

如果 `glossary.json` 已经存在，将新提取的术语与现有术语比较：

1. **新术语（term_id 不存在）**：直接加入
2. **重复术语（同一 term_id）**：用新来源的值覆盖旧值，并把旧值记录到变更日志中
3. **同一来源内部的冲突**（同一 term_id 在同一来源中出现多次，译法不同）：列出冲突条目让用户逐条裁决

冲突展示格式：
```
发现 1 条术语存在冲突译法：

homology：
  · 同调（来源：新英汉数学词汇 第3章）
  · 同源性（来源：新英汉数学词汇 第7章）
  · 二者均保留

请选择保留哪个译法？（输入 1 或 2 或 3）
```

### 第三步：排序与安全写入

将最终结果按英文术语字母顺序排序后写入 glossary.json，然后自动导出 Excel。所有输出文件统一扁平存放在来源文件所在目录下的"术语库"文件夹中。

排序 + 连续编号 + 写入 + 导出的顺序：

1. `terms.sort(key=lambda t: (t.get("en", "").lower(), t.get("cn", "").lower()))` — 按 en -> cn 两级排序
2. `for i, t in enumerate(terms, 1): t["idx"] = i` — 重新连续分配 idx
3. 写入 `glossary.json`
4. 调用 `glossary_export.py export` 导出 Excel（新导出成功后删除旧 .xlsx）
5. 对 JSON 和 Excel 都要做排序+重编号，保证 idx 连续无断层

如果 `openpyxl` 缺失或导出失败，保留已经原子写入的 JSON，但必须报告
“JSON 已完成、Excel 待完成”，不得声称整个构建流程已经完成。补齐依赖后再单独
运行 `scripts/glossary_export.py export`。

依赖齐全时保持三者一致：JSON（事实源）→ Excel（导出）→ Web 前端（读取 JSON
展示）。`_save_terms()` 统一处理此流程；Excel 暂缺时，JSON 仍是可继续工作的
事实源。

**重要：Excel 导出后将旧的 .xlsx 文件删除，只保留最新一份。** 导出的 Excel 文件命名为 `glossary_YYYY-MM-DD.xlsx`，如果同一天多次导出会覆盖，不同日期导出则删除前一天的文件。

## 维护操作与Web管理界面（可更新库模式）

> **模板文档**：`references/glossary-web-template.md` — 详细记录了 Web 界面模板的所有可定制点（路径、端口、字段、配色、文案等）。后续建立新的术语库维护网页时，阅读该文档按需修改即可。

构建完成后，可从 package 根目录启动本地 Web 服务器：

```bash
python3 scripts/glossary_web.py \
  --glossary "/absolute/path/to/glossary.json"
```

默认只监听 `127.0.0.1:7788` 并打开系统浏览器。无图形界面环境使用
`--no-browser`。界面没有身份认证；除非用户明确理解风险并添加
`--allow-remote`，不得绑定非 loopback 地址。使用完毕后优先在启动终端按
`Ctrl+C` 停止服务器。

**文件说明**：
- `scripts/glossary_web.py` — Web 管理界面模板（单文件 Flask 应用，内嵌 HTML/CSS/JS）
- `scripts/glossary_backup.py` — 备份脚本（扩充流程手动触发）
- `scripts/glossary_build.py` — CSV/TSV/JSON/YAML 结构化建库入口
- `scripts/glossary_export.py` — Excel 导入导出脚本

界面支持：

- 🔍 **搜索** — 输入即搜，前缀匹配英文/中文
- 👁️ **查看** — 点击术语所在行，展示完整字段（含统计栏：总数、来源、首字母分布）
- ✏️ **修改** — 在详情中编辑，显示前后对比，二次确认后修改
- 🗑️ **删除** — 二次确认后删除
- ➕ **新增** — 填写英文+中文+词性+子领域+来源，自动查重

写操作（修改/删除/新增）自动记录到 `修改记录.md` 并刷新 Excel 导出。所有写操作均自动按 en → cn 排序并重新分配连续 idx。JSON / Excel / Web 前端三者随时保持同步。

### 新术语库部署步骤

1. 保持脚本位于 package 的 `scripts/` 中，不复制或改写模板。
2. 在用户明确选择的工作目录创建 `glossary.json`。
3. 从 package 根目录运行上述启动命令，并通过 `--glossary` 传入数据路径。
4. 需要改变端口时传 `--port`，不修改源码。
5. 验证搜索、新增、编辑、删除、日志和 Excel 刷新均只影响该数据目录。

### 第4问：是否备份

按以下内容提问：

```
header: "预先备份"
question: "扩充前是否需要备份当前术语库？"
options (multiSelect: false):
  - label: "需要（推荐）"
    description: "扩充前自动备份 glossary.json 到备份文件"
  - label: "不需要"
    description: "直接扩充，不额外备份"
```

### 扩充操作（CLI 端）

如果用户想利用新的术语对照资料对术语库进行大范围扩充，需要在终端输入精确指令：

> **"我想扩充当前术语库"**

只有这一句精确匹配才会触发扩充流程。skill 按顺序引导用户：

1. 先问"请提供用于扩充的源文件路径"
2. 验证路径存在后，询问第4问（是否备份）
3. 用户选择备份时，先运行 `scripts/glossary_backup.py` 备份现有 `glossary.json`，确认备份成功后再继续
4. 走构建流程（解析→提取→冲突检测→合并→写入）
5. 完成后自动刷新 Excel 并生成扩充记录

**注意：第4问是扩充流程专属问题，不在初始构建的四问交互流程中。初始构建的第3问之后直接进入构建流程，不需要第4问。**

#### 扩充记录日志

扩充完成后，必须在术语库目录生成 `扩充记录.md`，包含两个表格：

**第一个表 — 新增术语**（无新增时显示"本次扩充无新增术语"）：

| 序号 | 英文术语 | 中文译名 | 词性 | 子领域 | 来源 | 例句(英文) | 例句(中文) | 创建时间 | 更新时间 |
|------|---------|---------|------|--------|------|-----------|-----------|----------|----------|

每行为一条新增术语的全部字段信息。序号按最终排序后的连续 idx。

**第二个表 — 替换术语**（无替换时显示"本次扩充无替换术语"）：

| 序号 | 词汇 | 替换前信息 | 替换后信息 | 变更原因 |
|------|------|-----------|-----------|----------|

每行为一条被替换术语，替换前后只填被修改的字段，格式为 `字段名：旧值 → 新值`，多字段用 `<br>` 分行。变更原因说明替换的动机（如"补全缺失字段""语义修正""来源更新"）。

#### 扩充后处理

1. JSON 按 en → cn 排序后重新连续分配 idx
2. 调用 `glossary_export.py` 重新导出 Excel（删除旧 .xlsx，只保留新导出的）
3. 生成 `扩充记录.md`（上述格式）
4. JSON 和 Excel 都要做排序+重编号，保证 idx 连续无断层

扩充完成后展示操作指引。

## 依赖检查

首次使用脚本时先做只读检查：

```bash
python3 -c "import flask, openpyxl, yaml"
python3 -c "import openai"  # 仅例句自动补全需要
python3 -c "import shutil; print(shutil.which('mdict') or 'missing')"  # 仅 MDX
```

缺少依赖时先向用户报告用途和安装范围，获得确认后再安装：

```bash
python3 -m pip install -r requirements.txt
python3 -m pip install -r requirements-ai.txt  # 可选
python3 -m pip install mdict-utils              # 仅 MDX，可选
```

不得自动安装依赖，不得读取未明确提供的密钥，不得把密钥写入术语库、日志或命令
输出。

## 写入与安全边界

- 只写入用户明确选择的术语库目录。
- 覆盖或批量扩充前先展示目标路径；用户选择备份时先运行
  `scripts/glossary_backup.py`。
- JSON 使用原子替换；新 Excel 导出成功后才清理旧 Excel。
- 不直接发布源词典、论文、扫描件或其他可能受版权约束的语料。
- Web 界面默认只绑定 loopback 地址，远程暴露需用户显式授权。
- AI 例句属于待审阅建议，不得当作原始文献证据。

## 与翻译 agent 的约定

> **完整使用指南**：`references/glossary-usage-guide.md` — 供第三方翻译 Agent 调用术语库的完整文档，包含查词流程、多义词消歧策略、示例代码。需要调用术语库的 Agent 应优先阅读该指南。

本 skill 只负责术语库的构建和维护，不直接调用翻译 agent。与翻译 agent 之间的接口约定：

- 翻译 agent 读取 `glossary.json`，建立 `{term_id → cn}` 映射表
- 翻译时优先按 `term_id` 精确查找，再按 en 子串匹配
- 同一个 en 在不同 field 下有不同 cn（多义术语），需根据文献上下文所属子领域以及语境选择
- 术语若有例句（`examples`），翻译 agent 应将原文上下文与例句对比，选择语义最接近的义项
- 术语库中例句缺失且用户同意调用外部模型时，可调用
  `scripts/glossary_enrich_examples.py`。必须用 `--model` 和 `--api-key`（或
  `MATH_GLOSSARY_MODEL`、`MATH_GLOSSARY_API_KEY`）显式配置；自定义
  OpenAI-compatible endpoint 使用 `--api-base`。生成结果需人工审阅。

``````

### [skills/matlab-runner/SKILL.md](https://github.com/VeryMath/AI4Math-MathTool/blob/e494f33de9ac1dca1707f7453639cf05a7cfa787/skills/matlab-runner/SKILL.md)

``````markdown
---
name: matlab-runner
description: "Use when a user explicitly requests MATLAB execution or verification, asks to inspect, test, generate, or modify MATLAB .m files, or needs MATLAB-specific functions, toolboxes, licenses, sessions, or environment evidence."
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# MATLAB Runner

Use an available MATLAB MCP Server as the execution layer. This skill is a lightweight, coding-agent-neutral routing, safety, diagnosis, and reporting layer; it does not replace specialized MATLAB skills or MATLAB's own testing, profiling, and resource-management facilities.

## 1. Strict trigger boundary

Load `matlab-runner` before the first workflow tool call only when at least one of these conditions is met:

- the user explicitly asks to use MATLAB, run MATLAB, or obtain a MATLAB-verified result;
- the task asks to execute, inspect, test, generate, or modify a MATLAB `.m` file;
- the task genuinely requires MATLAB-specific functions, toolboxes, files, licenses, shared-session state, or environment evidence.

Do not load or run MATLAB merely because MATLAB could solve the problem. In particular, do not trigger for:

- ordinary mathematical derivations or calculations that do not request MATLAB evidence;
- generic programming questions;
- another language's code or toolchain;
- MATLAB code-only requests that explicitly require no execution, file creation, inspection, or tools;
- actions restricted to another named tool.

Respect boundaries such as “do not run,” “do not modify,” “do not create files,” “do not overwrite,” and “static analysis only.”

When the skill applies, the order is:

```text
Skill "matlab-runner"
→ optional task-specific reference
→ required MATLAB MCP or project tool
```

Never call MATLAB first and load the skill afterward.

## 2. Resolve references relative to this skill

The detailed rules are stored beside this file. Resolve every reference path relative to the directory containing this `SKILL.md`; never assume a fixed client-specific installation path.

Read only the relevant file:

- numerical accuracy, ODEs, residuals, statistics, complex output, or reproducible randomness: `./references/numerical-safety.md`
- memory, large arrays, Monte Carlo, batching, runtime, or output-volume assessment: `./references/resource-safety.md`
- file creation, name collisions, shared-session protection, test-file naming, or recovery after errors: `./references/file-session-safety.md`

Do not load all references by default. Do not inspect unrelated project files merely to prepare an answer. If the client cannot resolve a required relative reference, keep the core safety rules below and report the limitation instead of guessing another installation path.

## 3. Use progressive, lightweight environment checks

Do not run a full MATLAB, MCP, version, license, and toolbox preflight before every task.

- If the required MATLAB MCP tool is already available, use the narrowest tool directly.
- A successful tool call is sufficient evidence that the required chain worked for that call; do not repeat installation or connectivity checks afterward.
- For ordinary base-MATLAB work, do not call toolbox detection.
- If a task depends on a named toolbox, function, or license, check only that requirement. Prefer one targeted lightweight MATLAB call that collects three genuinely independent evidence channels when relevant: product detection such as `ver`, function resolution such as `which` or `exist`, and the named license test. A successful MATLAB call is not product-detection evidence, and `license('test',...) == 1` does not prove that the product or function is installed and resolvable. Use broad toolbox detection only when the user explicitly asks for an installed-toolbox or version list, or when targeted evidence is insufficient.
- Describe availability in the current MATLAB environment. If product, function, and license evidence disagree, report the conflict and the practical usability of the required function; do not invent the underlying installation cause. Do not claim a product is definitively uninstalled, misconfigured, or unlicensed unless the returned evidence supports that exact cause.
- If a call fails, perform only the smallest next check needed to locate the failing layer.
- Keep lightweight probes syntactically simple. Prefer ordinary top-level statements and a direct `if`/`else` over local or nested helper functions when the same evidence can be collected without them.
- Never install, reinstall, update, or reconfigure MATLAB, the MCP Server, Agentic Toolkit, or a toolbox unless the user explicitly asks for environment setup.

Do not use shell commands as a hidden environment preflight when MATLAB MCP tools are available.

## 4. Use MATLAB MCP, not a shell substitute

Use MATLAB MCP tools whenever they are available. Do not invoke MATLAB through PowerShell, bash, a terminal, or `matlab.exe -batch` as an unrequested workaround.

Never claim that MATLAB ran unless a MATLAB MCP tool returned execution output. If the MCP server is unavailable, report that limitation rather than silently switching execution routes.

## 5. Discover and choose the narrowest correct tool

Before the first MATLAB call, inspect the current tool catalog and match capabilities and argument schemas. Coding agents may expose the same MCP capability with a bare name, a server prefix, or a namespace. Use the actual exposed tool name and its returned schema. Do not invent a client-specific prefix.

Match these logical capabilities rather than literal names:

| Task | MATLAB MCP capability |
|---|---|
| Short code, direct calculations, targeted lightweight checks | `evaluate_matlab_code` |
| Run an existing MATLAB program | `run_matlab_file` |
| Run a MATLAB unit-test file | `run_matlab_test_file` |
| Static Code Analyzer inspection only | `check_matlab_code` |
| MATLAB version and installed toolboxes | `detect_matlab_toolboxes` |

Do not use a general execution capability when a dedicated test, static-analysis, or toolbox capability fits. If multiple tools appear to match, compare their descriptions and parameter schemas before choosing. If no MATLAB MCP capability is exposed, report `MCP_UNAVAILABLE`; do not fall back to a shell command merely because a MATLAB executable exists.

Follow the selected tool's actual argument schema. When an evaluation capability accepts `project_path`, pass the absolute path of the intended project directory. For file and test capabilities, pass an absolute `script_path` when that parameter is present. Never redirect MATLAB to an unrelated folder.

## 6. Execution discipline and core safety

Before a MATLAB call:

1. identify the requested result, precision, file effects, named toolbox needs, output size, and safety constraints;
2. send the smallest complete code block that can answer the request;
3. decide what MATLAB must print to support every planned conclusion;
4. for file writes, check the destination first;
5. for expensive tasks, assess feasibility before allocating data;
6. before treating an analytical solution, expected value, reference dataset, or acceptance target as ground truth, validate the reference itself with the cheapest relevant condition or invariant.

Never send placeholders, unfinished ellipses, pseudocode, dummy loops, no-op assignments, or incomplete expressions to MATLAB.

Keep the requested computation separate from optional diagnostics. Do not append exploratory API calls, default-value probes, version checks, or other diagnostics to a core computation unless the user requested them or they are required to interpret the result. Avoid dumping large arrays or logs; return summaries unless the full output is necessary.

Core rules:

- Preserve the shared MATLAB session. Do not use `clear`, `clearvars`, `clear all`, `clc`, `close all`, or restart MATLAB unless explicitly requested and necessary.
- Do not overwrite, delete, rename, or modify an existing file without explicit authorization.
- Do not create a large array or begin an expensive simulation when a lightweight assessment already shows serious risk.
- Do not automatically run a safer alternative when the user asked only for an assessment or unexecuted example code.
- Treat official environment output, theoretical calculations, and unmeasured estimates as different evidence categories.
- Before pointwise numerical comparison, verify that sample points, lengths, orientation, and dimensions correspond. Do not allow accidental row-versus-column implicit expansion to create a matrix of cross-comparisons.
- Keep a human in the loop for consequential execution or file changes when permissions request approval.

## 7. Classify failures by layer

Use the most specific supported category; do not guess. If evidence does not distinguish the layer, use `ENVIRONMENT_UNRESOLVED` and state what remains unknown.

| Error type | Use when |
|---|---|
| `SKILL_NOT_LOADED` | A MATLAB workflow required this skill, but it was not loaded or the load failed; stop before further MATLAB work. |
| `MCP_UNAVAILABLE` | The MATLAB MCP server or required MCP tool is not configured, exposed, or connected. |
| `MCP_TOOL_TIMEOUT` | A dispatched MATLAB MCP call exceeded the client or tool timeout. Do not infer from the timeout alone whether MATLAB executed the code. |
| `MATLAB_SESSION_UNAVAILABLE` | The MCP layer responds, but no usable MATLAB process or shared session is available. |
| `TOOLBOX_UNAVAILABLE` | A required toolbox, function, or license is unavailable. State which condition was actually checked. |
| `MATLAB_EXECUTION_ERROR` | MATLAB accepted the execution request but the code produced a syntax or runtime error. |
| `MATLAB_TEST_FAILURE` | The MATLAB test tool ran successfully, but one or more tests failed or were incomplete. |
| `VALIDATION_FAILURE` | MATLAB execution succeeded, but the result failed the requested numerical, file, or acceptance criterion. |
| `ENVIRONMENT_UNRESOLVED` | Available evidence is insufficient to distinguish MCP, session, installation, or another environment layer. |

For an error, report:

- error type;
- stage where it occurred;
- direct evidence from the tool result;
- the smallest reasonable next action.

Do not call a failed test an execution error, and do not call a numerically unacceptable result a MATLAB runtime error. A reference solution that fails its initial condition, boundary condition, defining equation, or another required invariant makes the intended numerical comparison invalid; classify the unresolved task as `VALIDATION_FAILURE`, even when MATLAB executed without a runtime error.

A failed MATLAB MCP call remains part of the execution history even if a later retry succeeds. When recovery completes the requested task, report `Completion status: success (after recovery)` and include the recovered error type, stage, direct evidence, and corrective action. Never replace the failed call with only the successful retry in the final account.

Classify a recovered MCP timeout as `MCP_TOOL_TIMEOUT`; do not silently relabel it as an ordinary success. If a validation formula, reference check, residual, dimension check, or acceptance test is corrected after a prior successful MATLAB run, disclose the earlier issue as a recovered `VALIDATION_FAILURE`.

Respect call budgets:

- An explicit maximum such as “at most one MATLAB call” or “do not call again” is a hard constraint. If the available call fails or produces an invalid validation result, do not exceed the limit; report the task as failed or partial and ask for permission before retrying.
- A preference or target such as “try to do this in one call” may be exceeded only by the smallest recovery call needed for correctness. Report the real total and state that the preferred call count was not met.
- Do not retry merely to improve wording, formatting, or optional diagnostics.

## 8. Evidence and faithful reporting

After execution:

1. compare the answer with the actual returned output;
2. check labels, units, formulas, filenames, function names, and summary values for internal consistency;
3. separate MATLAB output from interpretation and optional suggestions;
4. never invent values, license states, runtime, peak memory, accuracy, or success claims;
5. count every MATLAB MCP call that was dispatched, including failed, corrective, and discarded calls. Do not describe only the final successful call as a single execution when earlier calls occurred.

When the user asks for the code actually sent to MATLAB, reproduce the exact relevant MCP payload. Include failed, timed-out, or partially executed calls when they affected the result. Do not delete a failing line and present the remainder as the complete executed code. If comments or sections are omitted, label the result as an excerpt or as executable statements rather than verbatim code.

A corrective MATLAB call must recompute every quantity whose validity depends on the corrected formula, reference, shape, or condition. Never hard-code values observed in an earlier call into a follow-up call as a substitute for recomputation or verification.

When the user asks to run faulty code unchanged, run it unchanged, return the genuine MATLAB error, and keep any repair separate.

## 9. Unified completion summary

After any task that invokes MATLAB, checks the MATLAB environment, runs tests, or creates or modifies files, end with a concise completion summary. Use natural wording and omit genuinely inapplicable lines, but always include `Completion status` and `MATLAB execution`.

Interpret completion status by whether the user's requested task was completed, not by whether the checked dependency was available:

- `success`: the requested calculation, inspection, availability check, or file task was completed;
- `success (after recovery)`: the task was completed after one or more disclosed failed calls;
- `partial`: only part of the requested deliverables was completed;
- `failed`: the requested core task was not completed.

For example, a successful check that proves `fmincon` is unavailable has `Completion status: success` and `Error type or limitation: TOOLBOX_UNAVAILABLE`; the unavailable dependency does not make the inspection itself partial.

Recommended fields:

```text
Completion status: success / success (after recovery) / partial / failed
MATLAB execution: yes / no
MATLAB tool calls: total N; successful S; failed F
Tools used: ...
Code or files created/modified: ...
Tests: passed / failed / not run
Validation: criterion and outcome
Result location: absolute path, when applicable
Recovered error: type, stage, evidence, and action, when applicable
Constraint compliance: met / not met, when the user imposed a tool-call or execution limit
Error type or limitation: ..., when applicable
```

The summary must make clear:

- what code or files were produced or changed;
- whether MATLAB actually ran and the truthful total number of MATLAB MCP calls;
- whether tests ran and passed;
- what numerical or file validation standard was used;
- where any result was saved;
- whether an explicit call-count or execution constraint was met.

Do not claim a file was generated when only inline code was shown. Do not relabel a three-call recovery as a one-call task merely because only the last call produced the accepted result. Return exact executed code only when requested; the completion summary is not a substitute for the actual output or error.

``````

## Optimization

MIT License

Copyright (c) 2026 VeryMath

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.


### [SKILL.md](https://github.com/VeryMath/AI4Math-Optimization/blob/2c28a860b9e034298c6dbfa560590eae2f661028/SKILL.md)

``````markdown
---
name: ai4math-optimization
description: Route AI4Math optimization tasks to the appropriate bundled skill package.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# AI4Math Optimization

Use this repository as a routing layer for optimization workflows.

## Packages

- `skills/cdopt-solver/`: CDOpt and manifold-constrained optimization
  modeling, validation, and runner generation. Read `SKILL.md`, README,
  references, and scripts before use.
- `skills/mip-solver/`: MIP and MILP modeling workflows.
- `skills/socp-solver/`: SOCP modeling and solver workflows.
- `skills/solver-setup/`: environment setup and troubleshooting for a solver
  already specified by the user or modeling task.
- `skills/osqp-solver/`: continuous convex QP modeling, OSQP execution,
  status gates, and independent solution or infeasibility-certificate checks.
- `skills/optskills/`: natural-language operations-research and LP modeling
  through released OptSkills problem-archetype cards. Read its `SKILL.md`,
  combined `skill_library/index.json`, and selected card files. Modeling is
  self-contained; choose the solver here and use `solver-setup` if that target
  needs environment setup.

Prefer package-local instructions over this router when running a concrete
workflow.

``````

### [skills/cdopt-solver/SKILL.md](https://github.com/VeryMath/AI4Math-Optimization/blob/2c28a860b9e034298c6dbfa560590eae2f661028/skills/cdopt-solver/SKILL.md)

``````markdown
---
name: cdopt-solver
description: Use when Codex needs to solve, reproduce, test, compare, generate examples for, or diagnose CDOpt manifold optimization workflows, including CDOpt package smoke tests, official problem description cards, Stiefel dictionary learning, SciPy wrappers, PyTorch/JAX/NumPy CDOpt examples, dependency checks, tiny CPU validation runs, comparison plans, or JSON result reporting.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# CDOpt Optimization

## Overview

Use this skill as a CDOpt-specific workflow extracted from the broader optimization skill. Keep the same core discipline: model first, run only after approval, and report from durable evidence.

The center is CDOpt and manifold-constrained optimization. If the problem is not a CDOpt or Riemannian/manifold workflow, say that and route to a broader optimization skill or repository-native solver path instead of forcing CDOpt.

## Interaction

If a new session has not chosen a language, ask only:

```text
Would you like to work in Chinese or English?
```

After the language is known, ask for the concrete CDOpt task or optimization problem directly. Do not begin with a long questionnaire.

Classify the task as one of these modes:

- **Package validation:** check whether CDOpt and its numerical stack are installed and usable.
- **Smoke test:** run the local manifold notebook suite or a tiny CPU-only CDOpt problem after approval.
- **Problem modeling:** turn a natural-language, LaTeX, paper, or official Problem Description card into a reviewed model.
- **Code adaptation:** study an official CDOpt example for reference, then adapt it only after the model has been reviewed.
- **Comparison experiment:** compare solvers, backends, or baselines only when the user asks for method selection, a report, or reproducibility evidence.
- **Failure diagnosis:** inspect dependency errors, API mismatches, solver status, feasibility, stationarity, or numerical warnings.
- **Result interpretation:** summarize saved JSON/log evidence, not just console snippets.

## Workflow

1. Read the task and identify whether CDOpt is actually appropriate.
2. Before modeling, generating code, or running validation, create a task workspace under `outputs/{run_id}/`. Put checkpoints, generated code, logs, JSON results, and summaries for this task under that directory. Use a short, stable `run_id` such as `2026-06-11-dictionary-learning` or `stiefel-backend-comparison`.
3. For package validation, run:

```bash
python3 scripts/check_cdopt_environment.py --json
```

If `cdopt` is missing, stop and give the exact install command you would need. Do not install without approval.

4. For optimization problems, write a modeling checkpoint before executable code:
   - source evidence
   - variables and domains
   - manifold type and shape
   - objective and constraints
   - data and dimensions
   - backend choice: NumPy, Torch, JAX, or neural-network layer wrappers
   - candidate solver route and ambiguities

5. Ask the user to confirm, revise, reject, or skip the interpreted model before generating solver code from unstructured input.
6. Use `references/INDEX.md` to load only the relevant reference:
   - local Problem Description cards for modeling prompts
   - official problem-code pairs for matched examples
   - implementation templates after model review
   - comparison and adapted-code review protocols when requested
7. Before any CDOpt solve, prefer the local post-install smoke test when it exists. Resolve its path from the `check_cdopt_environment.py` JSON report (`smoke_test.path`) or the `CDOPT_SMOKE_TEST` environment variable; the default location is `~/cdopt_manifold_tests/run_all_notebooks.py`:

```bash
python3 "${CDOPT_SMOKE_TEST:-$HOME/cdopt_manifold_tests/run_all_notebooks.py}"
```

Treat this as installation/API validation, not as an application benchmark. Ask before running it unless the user already approved CDOpt validation in the current task.

8. For a standalone runner, generate the script inside the task workspace first, then run only after approval. Three generators are available:

- SciPy-optimization family (Stiefel dictionary learning):

```bash
python3 scripts/write_stiefel_dictionary_runner.py --output-dir .local/cdopt-runs/dictionary_learning_torch_scipy
python3 .local/cdopt-runs/dictionary_learning_torch_scipy/run_dictionary_learning.py --help
```

- Constrained neural-network family (PyTorch Stiefel-constrained layer):

```bash
python3 scripts/write_constrained_layer_runner.py --output-dir .local/cdopt-runs/constrained_layer_torch
python3 .local/cdopt-runs/constrained_layer_torch/run_constrained_layer.py --help
```

- Constrained RNN/LSTM family (PyTorch sequence models):

```bash
python3 scripts/write_constrained_rnn_runner.py --output-dir .local/cdopt-runs/constrained_rnn_torch
python3 .local/cdopt-runs/constrained_rnn_torch/run_constrained_rnn.py --cell-type rnn --help
python3 .local/cdopt-runs/constrained_rnn_torch/run_constrained_rnn.py --cell-type lstm --help
```

Keep the default run CPU-only, small, deterministic, synthetic-data, and JSON-producing. The `.local/cdopt-runs/...` paths above are maintainer examples; for user tasks, prefer `outputs/{run_id}/generated/...` and `outputs/{run_id}/results/...`.

9. For a comparison experiment, write `comparison_plan.md` before executable changes or runs. Keep the matrix minimal and explicit: methods/backends/baselines, shared data and dimensions, seed and initialization policy, stopping criteria, budget limits, metrics, artifact names, and known fairness caveats. Ask the user to approve the plan before running any comparison or expanding the matrix.

10. Report from saved artifacts. Prefer a JSON summary containing solver status, objective value, iterations, evaluations, gradient norm or stationarity proxy, feasibility, elapsed CPU time, CDOpt version/path, and command.

CDOpt solver summaries, comparison tables, and search improvements are
numerical evidence, not proof. If they create a theorem claim or proof
obligation, route the claim to `proof-blueprint-review` or
`lean-formalization`.

## CDOpt Patterns

Use these patterns as starting points after the mathematical model is reviewed.

### SciPy Wrapper

Use for small manifold problems and official SciPy-style examples.

```python
import cdopt
import scipy as sp

M = cdopt.manifold_torch.stiefel_torch((n, n), device=device, dtype=dtype)
problem_obj = cdopt.core.problem(M, obj_fun, beta="auto")

result = sp.optimize.minimize(
    problem_obj.cdf_fun_vec_np,
    problem_obj.Xinit_vec_np,
    jac=problem_obj.cdf_grad_vec_np,
    method="L-BFGS-B",
    options={"maxiter": 50, "gtol": 1e-6},
)
```

Use `L-BFGS-B` as the default tiny-run route. Treat CG as optional comparison evidence, especially if it exits with precision-loss warnings.

### Official Example Families

- Stiefel/Torch/SciPy: dictionary learning.
- Stiefel/JAX/JIT: JAX dictionary learning.
- NumPy Stiefel with derivatives: nonlinear eigenvalue or Kohn-Sham style examples.
- Oblique/Torch/SciPy: low-rank nearest correlation estimation.
- Sphere/NumPy: Bose-Einstein condensates.
- Symplectic Stiefel/Torch: symplectic eigenvalue problem.
- CDOpt neural-network layers: constrained Conv2d, Linear, RNN, LSTM, or JAX/Flax layer wrappers.

For distributed PyTorch examples, require a separate run plan, resource estimate, and approval. They are not smoke tests.

## Review Levels

Use the lightest review that matches the task risk:

- **Model review:** always required for optimization problems. Check the manifold, variables, dimensions, objective, constraints, backend, and solver route before code.
- **Code adaptation review:** required when adapting official examples, mixing backends, using distributed training, or preparing external results. Check that the manifold constructor, objective, gradients, data, initialization, stopping criteria, and reported metrics match the reviewed model. Do not copy official code verbatim without tying it back to the reviewed model.
- **Conclusion review:** required for comparison, tuning, publication, or delivery. Accept numerical claims only when they are supported by saved JSON/log artifacts and documented limitations.

Do not add a separate code-review step for pure dependency probes, static runner generation, or smoke tests that only validate package/API availability.

## Approval Gates

Ask before:

- installing or upgrading CDOpt, PyTorch, JAX, SciPy, or related dependencies
- running generated solver code
- running the local CDOpt smoke-test notebook suite
- running anything beyond a tiny CPU-only validation
- running a comparison experiment or expanding a comparison matrix
- changing Python environments, conda environments, paths, or system packages
- accepting final mathematical conclusions from numerical output
- copying official code verbatim instead of adapting a reviewed model

Dependency probing and static code generation are safe. Actual solver execution is not automatically safe.

## Output Layout

For every task, create and use one task workspace:

```text
outputs/{run_id}/
├── modeling_checkpoint.md
├── plan.md
├── generated/
├── logs/run.log
├── results/solver_summary.json
└── RUN_SUMMARY.md
```

For comparison experiments, extend the same workspace:

```text
outputs/{run_id}/
├── modeling_checkpoint.md
├── comparison_plan.md
├── generated/
├── logs/
├── results/
│   ├── method_a.json
│   ├── method_b.json
│   └── comparison_table.csv
└── COMPARISON_SUMMARY.md
```

Create only the files needed for the task.

## Failure Signals

Call out these signals explicitly:

- `cdopt` missing or imported from an unexpected path
- Torch/JAX/NumPy backend mismatch
- wrong manifold shape or dtype/device mismatch
- missing objective gradient only when the chosen template requires it
- infeasible or high feasibility residual
- large gradient norm or stationarity proxy after termination
- SciPy precision-loss status
- CDOpt `beta="auto"` warnings that affect logs but not correctness
- copied official example code that was not tied back to a reviewed model
- cross-method claims made with different data, seeds, stopping criteria, budgets, or metrics
- conclusions that rely on console snippets or chat memory instead of saved artifacts

## Resources

- `references/INDEX.md`: navigation for local cards, official pairs, templates, comparison protocols, and adapted-code review checks.
- `references/problem-descriptions/`: local CDOpt Problem Description cards.
- `references/example_prompts.md`: ready-to-paste `$cdopt-solver` prompts for each card and template family.
- `references/few_shots/cdopt_official_pairs.md`: official problem-code pairs, read only for the matched example.
- `references/cdopt_official_examples.md`: implementation template notes after model review.
- `scripts/check_cdopt_environment.py`: safe dependency and path probe.
- `scripts/write_stiefel_dictionary_runner.py`: writes a tiny deterministic CPU Stiefel dictionary-learning runner.
- `scripts/write_constrained_layer_runner.py`: writes a tiny deterministic CPU PyTorch Stiefel-constrained-layer training runner.
- `scripts/write_constrained_rnn_runner.py`: writes a tiny deterministic CPU PyTorch RNN/LSTM constrained training runner.

``````

### [skills/mip-solver/SKILL.md](https://github.com/VeryMath/AI4Math-Optimization/blob/2c28a860b9e034298c6dbfa560590eae2f661028/skills/mip-solver/SKILL.md)

``````markdown
---
name: mip-solver
description: Models and solves mixed-integer linear programs, including binary, integer, and continuous decision variables with linear objectives and constraints.
metadata:
  author: "李爽夕"
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

<!-- 作者：李爽夕 -->

# 混合整数规划（Mixed-Integer Programming, MIP）求解

## 适用场景

- **混合整数线性规划**：线性目标、线性约束，部分或全部变量为整数。
- **二进制决策问题**：选址、指派、覆盖、启停、固定费用建模。
- **组合优化建模**：背包、TSP、排产、车辆路径、网络设计等。
- **可线性化问题**：逻辑约束、Big-M、indicator、SOS1/SOS2 等。

**输入**：可以是自然语言/应用题，也可以是矩阵、JSON、已有模型代码或求解器报错。

## Quick Start（先做这个）

按下面清单执行并在回答中保留结构。环境准备必须先于求解。

- [ ] **求解器选择与环境准备**：
  1. 本建模任务先确认问题类型为 MIP/MILP，并明确用户或当前任务已选定的求解器和接口。
  2. 目标需要安装或配置时，将求解器名称、接口、Python 环境及实际报错交给 `../solver-setup/SKILL.md`；该 skill 只配置指定目标。
  3. 配置后由本任务继续求解；配置失败时，由本任务决定下一步，必要时走 GitHub 搜索路径。
- [ ] 路径判断：用户给的是自然语言、矩阵/JSON、代码，还是要求从 GitHub 找代码。
- [ ] 符号化：列变量、变量类型、目标、约束和单位。
- [ ] 数值化：给出矩阵、JSON，或直接用求解器 API 建模。
- [ ] 求解并报告：状态、目标值、变量值、MIP gap、求解时间。
- [ ] 验证：使用原问题独立计算目标值、所有约束误差及整数误差；报告可行解、最优界、MIP gap 和终止原因。未取得最优性证据时，仅报告可行解或未知状态。
- [ ] 示例参考：[examples.md](examples.md)。

## 执行流程（三条路径）

```mermaid
flowchart LR
  A[Matrix_or_JSON]
  B[Natural_language]
  C[GitHub_search]
  A --> A1[Build_or_solve_mip]
  B --> B1[Restate]
  B1 --> B2[Clarify_or_assume]
  B2 --> B3[Symbolic_model]
  B3 --> B4[Numeric_or_solver_API]
  B4 --> B5[Solve_and_report]
  A1 --> B5
  C --> C1[Search_GitHub_for_MIP_code]
  C1 --> C2[Fetch_and_adapt_code]
  C2 --> C3[Run_and_report]
```

### 路径 A：已有矩阵、JSON 或模型

1. 核对维度、变量类型、上下界、约束方向和目标方向。
2. 优先复用已有建模结构，避免把稀疏模型强行转成稠密矩阵。
3. 使用可用求解器求解，并保存求解器状态和日志要点。

### 路径 B：自然语言 / 应用题

用户未给数字矩阵时，不要先索要 JSON。按下面顺序推进：

| 步骤 | 内容 |
| --- | --- |
| 1. 重述 | 用一两句话复述题意，便于用户确认。 |
| 2. 变量 | 列出变量名称、含义、单位、类型（binary/integer/continuous）。 |
| 3. 模型 | 写出目标函数和约束，并标明 `<=` / `>=` / `=`。 |
| 4. 求解 | 建模求解，报告目标值、变量值、gap 和状态。 |
| 5. 解释 | 用 1-2 句解释业务含义，必要时说明假设。 |

### 路径 C：GitHub 搜索开源代码

当本地无可用求解器，或用户明确要求从 GitHub 找代码时，搜索：

```text
site:github.com mixed integer programming solver python <problem feature>
```

优先选择近期维护、有 README、纯 Python 或主流求解器接口的项目。抓取
README 和关键文件后，适配用户数据并注明来源。

## 输出模板（推荐）

```markdown
### 环境与依赖
- Python 版本：...
- 可用求解器：...
- 选用求解器：...

### 问题重述
...

### 符号化模型
- 决策变量：...
- 目标函数：...
- 约束：...

### 求解结果
- status: ...
- objective: ...
- variables: ...
- mip_gap: ...

### 验证与解释
...
```

``````

### [skills/optskills/SKILL.md](https://github.com/VeryMath/AI4Math-Optimization/blob/2c28a860b9e034298c6dbfa560590eae2f661028/skills/optskills/SKILL.md)

``````markdown
---
name: optskills
description: Use when a coding agent must model or solve a natural-language operations-research problem by selecting from the released OptSkills problem-archetype cards, or when the user explicitly asks to update this standalone OptSkills library from its official upstream repository.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# OptSkills

Use this package independently for problem modeling. It does not require the
OptSkills training, agent, chat, or embedding system. Solver environment setup
can use the separate `solver-setup` skill as described in step 6.

## Lightweight version check

At the start of every normal use, read only the `Upstream snapshot commit` line
from `SOURCES.md` and run
`git ls-remote https://github.com/fujiwaranoM0kou/OptSkills.git HEAD`. Compare
only those two commits; do not fetch or inspect upstream cards. If they match,
continue silently. If they differ or the lookup fails, give at most one short
note and continue with the packaged cards without retrying. Read `UPDATE.md`
and inspect upstream content only when the user asks to update.

## Normal use

1. Restate the user's sets, parameters, decision variables, objective,
   constraints, units, and assumptions.
2. Read `skill_library/index.json`. Compare the problem structure with each
   entry's `name` and `description`, then select one to three candidates.
3. Read only the selected files using their relative `path` fields. Never
   invent a path from a skill ID.
4. Choose the closest card by variables, objective, and constraint structure.
   If none fits, say that no released card matched and continue with general
   mathematical modeling without claiming a card was used.
5. Apply the card to the user's actual data. Card examples are guidance, not
   proof that the new model is correct.
6. Choose the solver in this modeling task, honoring the user's choice, model
   requirements, and actual library and license availability. If the chosen
   solver needs installation or configuration, use `solver-setup` when available
   (in this repository: `../solver-setup/SKILL.md`). Pass the specified solver,
   interface, any version requirements, target Python environment, and observed
   setup error. That skill only configures the named target; solver choice and
   solving remain here. Resume after setup, using only libraries and licenses
   actually available. If setup support is unavailable or fails, explain the
   missing conditions and continue with work the current environment supports.
   Ask before installing dependencies unless the user has already authorized it.
7. Check solver status before reading values. Recompute the objective and the
   problem's key constraints whenever execution is possible.
8. Report separately: selected card, completed model, solver execution,
   constraint checks, and unresolved limitations.

## Explicit update requests

Only when the user asks to update or synchronize OptSkills, read `UPDATE.md`
and follow it. Do not update during an ordinary modeling task.

## Source boundary

The files under `skill_library/` are released upstream material. Do not rewrite
them as part of normal use. If a card contains a placeholder, missing
dependency, inconsistent notation, or suspected error, correct the active task
explicitly, report the issue, and leave the card unchanged until an upstream
release replaces it.

``````

### [skills/osqp-solver/SKILL.md](https://github.com/VeryMath/AI4Math-Optimization/blob/2c28a860b9e034298c6dbfa560590eae2f661028/skills/osqp-solver/SKILL.md)

``````markdown
---
name: osqp-solver
description: >-
  Model, solve, update, reproduce, and diagnose continuous convex quadratic
  programs with the OSQP Python interface, including canonical-form conversion,
  sparse CSC data, solver-status gates, residual checks, infeasibility
  certificates, warm starts, repeated parametric QPs, and academic citation.
  Use when a task names OSQP, osqp Python, operator-splitting QP, convex QP,
  model-predictive-control QP, portfolio QP, or asks to reproduce or debug OSQP
  results. Do not use for mixed-integer, nonconvex quadratic,
  nonlinear-constraint, or general conic/SOCP problems.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# OSQP Solver

## Scope

Work only with the continuous convex QP

\[
\begin{array}{ll}
\operatorname{minimize} & \frac12 x^\top P x + q^\top x \\
\operatorname{subject\ to} & l \leq A x \leq u,
\end{array}
\qquad P=P^\top\succeq 0.
\]

Treat OSQP as a numerical solver, not as a modeling oracle. Derive the model,
check dimensions and convexity, solve, and then independently verify what the
returned status means.

Route elsewhere when the task contains integer variables, a genuinely
indefinite \(P\), nonlinear constraints, or cones that cannot be represented by
linear bounds. Do not claim that failure to detect nonconvexity proves
convexity.

## Workflow

### 1. Freeze the interpreted model

Write a short modeling checkpoint before executable code:

```text
source:
variables and units:
objective before conversion:
constraints before conversion:
canonical P, q, A, l, u:
dimensions and expected sparsity:
why P is positive semidefinite:
requested accuracy and runtime budget:
ambiguities:
```

Confirm any interpretation that changes the mathematics. Keep the factor
\(\tfrac12\) visible: if the original quadratic is \(x^\top Qx\), then OSQP
usually needs \(P=2Q\).

### 2. Inspect the environment

Run the non-mutating probe:

```bash
python3 scripts/check_osqp_environment.py --json
```

Require `osqp`, `numpy`, and `scipy`. If they are missing, report:

```bash
python3 -m pip install 'osqp>=1,<2'
```

Obtain approval before changing an existing environment. Do not infer solver
availability from a package listing alone; import it with the probe. Require
`ready: true`: an importable but unsupported OSQP major version is not ready
for this runner.

### 3. Construct solver data deliberately

- Store `P` and `A` as `scipy.sparse.csc_matrix`.
- Reject materially asymmetric input. For differences within the declared
  symmetry tolerance, construct one canonical symmetric `P` and use that same
  matrix for the PSD, objective, stationarity, setup, and update checks. Pass
  its upper triangle to OSQP because the solver uses upper-triangular storage.
- Encode one row of \(l\leq Ax\leq u\) per equality, interval, lower bound, or
  upper bound. Use `numpy.inf` for open sides.
- Check `P.shape == (n, n)`, `q.shape == (n,)`, `A.shape == (m, n)`, and
  `l.shape == u.shape == (m,)`.
- Check `l <= u`, finite `P`, `q`, and `A`, and the scale of every row and
  column. Avoid accidental dense construction for large problems.

For small reviewable JSON problems, use
`scripts/solve_qp.py`. Read `references/python-api.md` before adapting the
runner to a production sparse model. The dense runner rejects inputs above
32 MiB, `n > 1000`, or more than `2,000,000` logical entries across `P` and
`A`.

### 4. Establish a baseline solve

Prefer the native Python interface for transparent solver data:

```python
import numpy as np
import osqp
from scipy import sparse

P = sparse.csc_matrix(...)
q = np.asarray(..., dtype=float)
A = sparse.csc_matrix(...)
l = np.asarray(..., dtype=float)
u = np.asarray(..., dtype=float)

model = osqp.OSQP()
model.setup(
    P=P,
    q=q,
    A=A,
    l=l,
    u=u,
    verbose=False,
)
result = model.solve()
```

Run defaults first unless the task already specifies settings. Record every
non-default setting. The bundled runner supports `osqp>=1,<2`. Use the OSQP v1
names `polishing` and `warm_starting`; consult `references/python-api.md` when
reproducing v0.6 code that used `polish` or `warm_start`, but preserve that
older reproduction in a separate pinned environment instead of passing it to
this runner.

Do not tune `rho`, `alpha`, scaling, or tolerances from folklore. First preserve
the baseline status, iteration count, residuals, and timing; then change one
justified setting at a time.

### 5. Apply the status gate

Interpret `result.info.status_val`, not a substring match on a log:

| Status class | Treatment |
| --- | --- |
| `solved` | Candidate solution; verify before accepting. |
| `solved inaccurate` | Tentative only; report the relaxed-status boundary and verify. |
| `primal infeasible` / `dual infeasible` | Candidate classification; verify the returned certificate. |
| inaccurate infeasibility | Tentative certificate only. |
| maximum iterations / time limit | No accepted solution; diagnose or revise the budget. |
| non convex | Reject the solve and revisit \(P\); detection is not exhaustive. |
| interrupted / unsolved / setup error | No mathematical conclusion. |

Never replace the status with a bare objective value or a visually plausible
vector.

### 6. Verify independently

For a feasible candidate \(x,y\), compute at minimum:

\[
\max\{\|(l-Ax)_+\|_\infty,\|(Ax-u)_+\|_\infty\},
\qquad
\|Px+q+A^\top y\|_\infty,
\]

also check the normal-cone/complementarity condition
\(y\in N_{[l,u]}(Ax)\), and recompute
\(\frac12x^\top Px+q^\top x\). Compare all residuals with the requested
absolute/relative tolerances and problem scaling.

Do not treat an objective below a known feasible optimum as an improvement
until feasibility has passed: a slightly infeasible numerical point can have a
spuriously lower objective.

For an infeasibility claim, verify the returned certificate using
`references/verification.md`. Reject zero or non-finite directions, normalize
the certificate by its infinity norm, and require a scale-aware strict negative
margin rather than accepting a value that is merely below zero. Distinguish:

- OSQP's reported residuals;
- an independent recomputation;
- the requested tolerances;
- any looser threshold used only for diagnosis.

### 7. Reuse setup for parametric QPs

For repeated problems with fixed dimensions and sparsity:

```python
model.update(q=q_new, l=l_new, u=u_new)
model.update(Px=Px_new, Ax=Ax_new)
result = model.solve()
```

OSQP automatically warm starts from the previous solution. Use
`model.warm_start(x=x0, y=y0)` only when supplying an intentional external
initial point.

Matrix updates may change numerical values but not the sparsity pattern. Re-run
`setup` when a pattern or dimension changes. Benchmark setup time separately
from update and solve time. Do not infer a speedup from one tiny, warm-started,
microsecond-scale observation.

### 8. Preserve evidence

Save durable artifacts under `outputs/<run_id>/`:

```text
model.md                 interpreted mathematics and assumptions
problem.json             exact small runner input, when used
settings.json            OSQP version and non-default settings
result.json              status, solution or certificate, and timings
verification.json        independently recomputed checks
run.log                  command and diagnostics
```

Report:

1. the exact QP and interface version;
2. status and whether it passed the gate;
3. objective, residuals, and certificate checks;
4. settings and warm-start/update behavior;
5. limitations and unresolved numerical concerns.

For published work, read `references/citation.md` and include the relevant
official OSQP citation.

When using the bundled CLI, preserve its machine-readable stream contract:
success writes exactly one JSON document to standard output, and errors write
exactly one JSON document to standard error. Reject `settings.verbose: true`.
Never use the input path as `--output`; use a run-specific destination because
a distinct existing output may be atomically replaced.

## Bundled Resources

- `scripts/check_osqp_environment.py`: inspect Python and OSQP dependencies
  without installing anything.
- `scripts/solve_qp.py`: solve and independently check a small dense JSON QP;
  use it as an auditable runner, not a large sparse-data format.
- `references/python-api.md`: source-backed Python setup, update, warm-start,
  settings, and version notes.
- `references/verification.md`: residual and infeasibility-certificate checks.
- `references/citation.md`: official publication citations.
- `references/*-example.json`: feasible, primal-infeasible, and
  dual-infeasible smoke problems.
- `requirements-test.txt`: minimal OSQP 1.x dependency for isolated numerical
  tests.

``````

### [skills/socp-solver/SKILL.md](https://github.com/VeryMath/AI4Math-Optimization/blob/2c28a860b9e034298c6dbfa560590eae2f661028/skills/socp-solver/SKILL.md)

``````markdown
---
name: socp-solver
description: >-
  Models and solves second-order cone programs and problems convertible to SOCP
  form using cvxpy with multiple solver backends (COPT, Gurobi, MOSEK, CPLEX,
  CLARABEL, ECOS, SCS, CVXOPT, COSMO). Handles linear objectives with
  second-order cone constraints, as well as problems reducible to SOCP such as
  portfolio optimization, robust optimization, and engineering design. When no
  local solver is available, searches GitHub for open-source SOCP solving code.
metadata:
  author: "李爽夕"
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

<!--
  作者：李爽夕
  Benchmark 数据来源：CBLIB 2014 (Conic Benchmark Library)
  https://cblib.zib.de/
  引用文献：Friberg, H.A. (2016). "CBLIB 2014: a benchmark library for conic
    mixed-integer and continuous optimization." Mathematical Programming
    Computation, 8(2), 191-214. DOI: 10.1007/s12532-015-0092-4
  许可证：Copyright (c) 2012, Zuse Institute Berlin and Technical University
    of Denmark. 可自由使用，须保留版权声明，不得虚假声称原创。
-->

# 二阶锥规划（Second-Order Cone Program, SOCP）求解

## 适用场景

- **标准 SOCP**：线性目标 + 二阶锥约束 `||A_i x + b_i||_2 <= d_i^T x + e_i`
- **可转化为 SOCP 的问题**：二次约束（通过 Cholesky 分解）、分式目标（通过 Charnes-Cooper 变换）、概率约束（正态分布假设下）、Group Lasso 等
- **投资组合优化**：最小化风险、最大化夏普比率、鲁棒组合等
- **鲁棒优化**：椭球不确定集下的线性规划鲁棒对等
- **工程优化**：天线阵列校准、塑性极限分析、FIR 滤波器设计等

**输入**：可以是**自然语言/应用题**，也可以是**已给的系数矩阵或 JSON**。

## Quick Start（先做这个）

按下面清单执行并在回答中保留结构。**环境准备必须先于求解**。

- [ ] **求解器选择与环境准备**：
  1. 本建模任务先确认问题类型为 SOCP，并明确用户或当前任务已选定的求解器后端
  2. 目标需要安装或配置时，将后端名称、cvxpy 接口、Python 环境及实际报错交给 `../solver-setup/SKILL.md`；该 skill 只配置指定目标
  3. 配置后由本任务继续求解；配置失败时，由本任务决定下一步，必要时走 GitHub 搜索路径
- [ ] 路径判断：用户给的是自然语言描述、矩阵/JSON，还是要求从 GitHub 找代码
- [ ] 求解器选择：优先使用可用求解器（COPT > Gurobi > MOSEK > CPLEX > CLARABEL > ECOS > SCS > CVXOPT > COSMO），无可用求解器时走 GitHub 搜索路径
- [ ] 问题类型：是标准的 SOCP（锥约束），还是可转化为 SOCP 的问题
- [ ] 输出重述（1-2 句）
- [ ] 列变量/目标/约束（符号化）
- [ ] 需要时提关键澄清问题，或明确写出假设
- [ ] 给出求解结果（状态、目标值、变量值）；独立计算原目标、线性和锥约束误差，核对转换前后的模型及适用条件。未经验证的结果不得标为已验证最优解。
- [ ] 用 1-2 句解释业务含义

## 执行流程（三条路径）

```mermaid
flowchart LR
  A[Matrix_or_JSON]
  B[Natural_language]
  C[GitHub_search]
  A --> A1[Build_or_solve_socp_via_cvxpy]
  B --> B1[Restate]
  B1 --> B2[Clarify_or_assume]
  B2 --> B3[Symbolic_model]
  B3 --> B4[Model_with_cvxpy]
  B4 --> B5[Solve_and_report]
  A1 --> B5
  C --> C1[Search_GitHub_for_SOCP_code]
  C1 --> C2[Fetch_and_adapt_code]
  C2 --> C3[Run_and_report]
```

### 路径 A：已有矩阵或 JSON

1. 核对维度：目标系数、约束矩阵、锥约束参数一致。
2. 直接用 `cvxpy` 建模求解。

### 路径 B：自然语言 / 应用题

用户未给数字矩阵时，Agent **不要**先索要 JSON。按下面交付物顺序推进：

| 步骤 | 内容 |
|------|------|
| 1. 重述 | 用一两句话复述题意，便于用户确认理解是否正确。 |
| 2. 符号化 | **变量表**：名称、含义、单位（若有）、是否非负。**目标**：min 还是 max，线性式。**约束**：逐条写出，标明是线性约束还是锥约束。 |
| 3. 数值化 | 把符号模型写成 `c`、锥约束参数等；或用 `cvxpy.Variable` + `cvxpy.SOC` 直接建模。 |
| 4. 求解与回答 | 给出最优值、各变量取值；必要时用一句话解释经济/物理含义。 |

### 路径 C：GitHub 搜索开源代码

当本地无可用的 SOCP 求解器（cvxpy 未安装，COPT/ECOS/SCS 均不可用），**或用户明确要求从 GitHub 找代码**时，走此路径。

**Step 1：搜索**
用 WebSearch 搜索 GitHub，关键词格式：
```
site:github.com second order cone programming solver python <问题特征>
```
例如：`site:github.com SOCP solver python cvxpy`、`site:github.com robust optimization second order cone python`

**Step 2：筛选**
- 优先选择 Star 数高、近期更新、有 README 的仓库
- 优先选择基于 cvxpy 或 numpy/scipy 的纯 Python 实现
- 确认代码支持 SOCP（不仅是 LP 或 QP）

**Step 3：获取代码**
用 WebFetch 抓取仓库的 README 和关键 Python 文件，理解其 API 和调用方式。

**Step 4：适配与运行**
- 将用户问题转化为该代码要求的输入格式
- 编写调用脚本，运行求解
- 若代码有 bug 或不适配，向用户说明并尝试修复

**Step 5：报告**
按下方输出模板给出结果，并注明代码来源（GitHub URL）。

## 输出模板（推荐）

回答尽量按以下模板组织（可省略不适用小节）：

```markdown
### 环境与依赖
- Python 版本：3.x.x
- 环境检测结果：
  - [已安装] numpy 2.x.x
  - [已安装] cvxpy 1.x.x
  - [已安装] scs 3.x.x (开源 MIT)
  - [未安装] coptpy — 商业软件，需单独安装和 License
  - [未安装] ecos — pip install ecos (1.5s, 安装成功 ✓)
- 安装操作记录：
  - pip install ecos → 成功 (version 2.0.14)
- cvxpy 已安装的求解器列表：['SCS', 'ECOS', 'OSQP']
- 本次 SOCP 可用后端：['SCS', 'ECOS']
- 选用求解器：SCS (COPT 不可用时的降级选择)

### 问题重述
...

### 符号化模型
- 决策变量：...
- 目标函数：...
- 线性约束：...
- 锥约束：...

### 数值化（可选）
- c: ...
- 锥约束参数: ...

### 求解结果
- status: ...
- objective: ...
- x: ...

### 约束验证
- 线性约束：最大违反 x.xx [OK]
- 锥约束：||A_i x + b_i|| <= d_i^T x + e_i [OK]

### 结果解释
...
```

## 歧义与澄清

- **最小化风险**：确认风险度量是方差还是标准差？默认标准差（锥约束形式）。
- **不确定集合**：确认形式（椭球、盒式、多面体）？默认椭球。
- **是否允许卖空**：投资组合问题中需确认，默认不允许卖空（`w >= 0`）。
- **风险厌恶系数**：若用户未指定，可设默认值 1.0 并注明假设。

## 范围与非 SOCP（本 skill 边界）

本文件针对**凸二阶锥规划**。若叙述中出现下列情况，应向用户说明**已超出纯 SOCP**：

- **整数 / 0-1 决策**（混合整数二阶锥规划 MISOCP）。
- **非凸二次约束**（如双曲旋转未转为锥形）。
- **半定规划（SDP）**（矩阵变量与线性矩阵不等式）。

可建议用户使用 `coptpy` 的整数能力或 MILP skill 处理整数部分。

## 求解器

求解器选择由本建模任务负责；选定后需要安装、许可证配置或环境排错时，将指定后端交给 `../solver-setup/SKILL.md`。

SOCP 求解器优先级：**COPT > Gurobi > MOSEK > CPLEX > CLARABEL > ECOS > SCS > CVXOPT > COSMO > GitHub 搜索**。

仅将支持模型全部约束的后端列为本次可用求解器。OSQP 用于带线性约束的凸 QP；包含一般二阶锥约束时，使用上述 SOCP 后端。

cvxpy 作为统一建模接口，可无缝切换后端求解器。开源首选 `CLARABEL`（Apache 2.0，同质嵌入内点法，2024），备选 `ECOS`（GPLv3）。商业首选 COPT。

### 常用求解器调用示例

```python
import numpy as np
import cvxpy as cvx

x = cvx.Variable(n)
objective = cvx.Minimize(c @ x)
constraints = [
    A_ub @ x <= b_ub,
    cvx.SOC(t, F @ x + g),   # ||F@x+g||_2 <= t
]

# CLARABEL（开源首选）
prob = cvx.Problem(objective, constraints)
prob.solve(solver=cvx.CLARABEL)

# COPT（商业首选，需 License）
prob.solve(solver=cvx.COPT)

# ECOS（开源备选）
prob.solve(solver=cvx.ECOS)

print(prob.status, prob.value, x.value)
```

## 手建模型（cvxpy 骨架）

直接用 `cvxpy` 建模时的骨架如下：

```python
import numpy as np
import cvxpy as cvx

x = cvx.Variable(n)
objective = cvx.Minimize(c.T @ x)

# 线性约束 + 二阶锥约束
constraints = [
    A_ub @ x <= b_ub,                    # 线性不等式
    A_eq @ x == b_eq,                    # 线性等式
    cvx.SOC(t, F @ x + g),               # 锥约束: ||F@x+g||_2 <= t
]

prob = cvx.Problem(objective, constraints)
prob.solve(solver=cvx.COPT)  # 或 cvx.ECOS, cvx.SCS, cvx.MOSEK

print(prob.status, prob.value, x.value)
```

## 求解状态（对用户说明）

- `optimal`：存在有限最优解。
- `infeasible`：可行域为空——约束矛盾。
- `unbounded`：目标无界——缺少必要约束。
- `optimal_inaccurate`：解精度不足——可尝试减小容差或换求解器。

## 建模示例

详见 [examples.md](examples.md)，包含 10 个完整示例（基本 SOCP、投资组合优化、夏普比率、鲁棒优化、多锥约束、概率约束、Group Lasso、最差情况风险、天线阵列校准 CBLIB nb_L2、塑性极限分析 CBLIB qssp30）。

## 建模提示

- 二阶锥约束的标准形式：`||A x + b||_2 <= d^T x + e`
- 使用 `cvxpy.SOC(t, x)` 其中 `t` 是标量变量，要求 `||x||_2 <= t`
- 投资组合风险项 `sqrt(w^T Sigma w)` 可通过 Cholesky 分解 `L L^T = Sigma` 转为 `||L^T w||_2` 放入锥约束

``````

### [skills/solver-setup/SKILL.md](https://github.com/VeryMath/AI4Math-Optimization/blob/2c28a860b9e034298c6dbfa560590eae2f661028/skills/solver-setup/SKILL.md)

``````markdown
---
name: solver-setup
description: >-
  Configure the Python environment for a solver already specified by the user
  or a modeling skill. Check the target interpreter and dependencies, install
  required packages, configure licenses and environment variables, troubleshoot
  setup errors, and report availability. Use for installing or repairing a named
  solver environment. Solver choice, problem modeling, and solving belong to the
  caller.
metadata:
  author: "李爽夕"
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

<!-- 作者：李爽夕 -->

# 配置指定求解器的环境

先取得明确的目标求解器，再配置它所需的环境。求解器由用户、OptSkills 或其他
建模任务决定；本 skill 不推荐、排序或替换求解器，也不建模、求解或搜索替代算法。

## 1. 明确配置目标

- 取得指定的求解器名称，以及已经确定的调用接口和版本要求（若有）。例如：
  COPT / `coptpy`，或 CLARABEL / `cvxpy`。
- 确定项目使用的 Python 解释器、虚拟环境或 notebook 内核。用户未指定时，
  先读取当前项目的环境配置，不自行切换系统默认 Python。
- 记录当前安装或许可证报错，以及已提供的许可证位置或服务配置。
- 缺少目标名称时，询问要配置哪个求解器。仅给出“我要解 LP”不足以开始安装；
  将选型交给用户或原建模任务。

## 2. 检查 Python 和目标依赖

以下命令中的 `python` 指目标项目实际使用的解释器；后续安装和检查使用同一个解释器。

```bash
python -c "import sys; print(sys.executable); print(sys.version)"
python -m pip --version
```

只检查目标求解器及指定接口所需的包、动态库和系统依赖，不扫描全部求解器。
用 `python -m pip show` 查看目标包的安装位置和版本，再导入其实际模块，区分
“未安装”“装在另一个环境”“版本或架构不匹配”“动态库无法加载”等情况。

按目标求解器的官方安装文档核对支持的 Python 版本和平台，并遵守项目已有版本约束。
只读取当前目标所需的资料；不维护求解器能力矩阵或优先级列表。

## 3. 安装并配置

- 在目标 Python 环境内，用 `python -m pip` 或项目已有的包管理方式安装缺失依赖。
  已满足要求的包不重装，不批量安装其他求解器，也不升级无关依赖。
- 安装遵循当前任务的授权；用户已要求安装或配置该环境时，不重复询问同一动作。
- 按官方文档配置目标求解器需要的许可证、许可证服务或环境变量。软件包安装成功
  不代表取得了完整许可证；只使用用户已有或实际取得的许可。
- 环境变量必须对后续求解进程生效。复用项目已有的启动或环境配置方式，说明
  生效范围及是否需要重启终端或 notebook 内核，不把一次性子进程的设置当成持久配置。
- 不输出许可证密钥或文件正文，也不将其写入公开仓库。

具体命令按目标求解器及操作系统确定，见 [配置场景](examples.md)。

## 4. 排查并说明是否可用

重新检查目标包的导入、版本、动态库和必要环境变量。许可证使用官方诊断工具或
接口提供的检查方式；按实际结果说明许可证类型、限制和错误，不仅凭导入成功就宣布可用。

如果许可证只能在真正求解时确认，说明依赖配置已完成、许可证尚待原任务确认。
不另造问题或运行求解示例来验证环境；真实求解和结果检查由原建模任务完成。

按具体错误处理解释器路径、Python/系统架构、包版本、动态库、许可证路径和
许可证服务连接问题。无法完成时说明原因及缺少的条件，不自行改用另一求解器。

返回简短的配置结果：

- 指定的求解器、调用接口和实际 Python 路径。
- 依赖版本，以及已执行的安装或配置操作。
- 许可证与环境变量的检查结果及生效范围。
- 环境是否可用；尚未确认的事项或阻碍。

完成后由原任务继续执行。单独调用时在配置结果处结束，不启动建模 skill。

``````

## Paper-Reading

MIT License

Copyright (c) 2026 VeryMath

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.


### [SKILL.md](https://github.com/VeryMath/AI4Math-Paper-Reading/blob/0071be6aa2ea320f5c5232176983adb04c6e0c65/SKILL.md)

``````markdown
---
name: ai4math-paper-reading
description: Route AI4Math paper-reading tasks to the appropriate bundled skill package.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# AI4Math Paper Reading

Use this repository as a routing layer for mathematical paper-reading
workflows.

## Packages

- `skills/paper-to-skill/`: run the full paper-to-skill workflow, including
  PDF preparation, triage, extraction, and synthesis. Read `SKILL.md` and
  `README.md` before use.
- `skills/math-paper-reading/`: paper-reading assistant modules. Start with
  `SKILL.md`, `README.md`, and `agent_router.md`.
- `skills/after-ocr/`: review formula-heavy OCR Markdown, apply evidence-backed
  local repairs, and maintain complete coverage and audit logs.
- `skills/graph-theory-paper-reading/`: deep-read graph theory papers and
  build structured LaTeX reports and proof trees.

Prefer package-local instructions over this router when running a concrete
workflow.

``````

### [skills/after-ocr/SKILL.md](https://github.com/VeryMath/AI4Math-Paper-Reading/blob/0071be6aa2ea320f5c5232176983adb04c6e0c65/skills/after-ocr/SKILL.md)

``````markdown
---
name: after-ocr
description: 对公式密集型 OCR Markdown 文献进行通篇审校、直接修复和验证。用于数学、物理、计算机、工程及相关学术扫描件的 OCR 结果，重点处理公式符号与二维结构误识、LaTeX/Markdown 数学边界、环境配对、定理与标题结构、正文 OCR 错字、页眉页脚和图表残留；适用于给定 Markdown 单文件、同书多个 OCR 版本，或同时提供原始 PDF/扫描件的审校任务。
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# After OCR

## 核心原则

- 把 OCR Markdown 当作待验证材料。能够渲染只说明语法可能可接受，数学内容仍可能有误。
- 覆盖全文。候选扫描器用于提高定位效率，不能替代逐段阅读。
- 先确认语义，再修改公式。优先依据原始扫描件、局部推导、定义和跨处一致性。
- 不确定的数学内容保留原文并写入日志，标为需人工或原件确认。
- 保护已有人工修订。审查前记录哈希；不得用重新 OCR 的整篇输出覆盖现有文件。
- 所有修改记录位置、旧内容、判断依据和新内容。

## 开始前

1. 确认交付模式：`修订并记录`、`仅审查记录` 或 `限定区间审查`。用户只要求审查、报告或禁止改源文档时，跳过源文档修改。
2. 确认目标 Markdown、原始 PDF/扫描件、图片目录、同书其他 OCR 版本和已有校对稿。任务禁止读取某类辅助材料时，记录“已确认存在但未读取”或“未找到”。
3. 记录文件绝对路径、SHA-256、总行数、任务目标区间和首尾结构。
4. 若目标范围超过 2000 行，按连续 500–1200 行分段；为每段维护覆盖区间。
5. 阅读 [错误类型库](references/error-taxonomy.md)。需要生成正式审校记录时，再读 [日志与覆盖规范](references/audit-schema.md)。

## 通篇审校流程

### 1. 全文静态扫描

运行候选扫描器：

```bash
python3 /path/to/after-ocr/scripts/scan_markdown_ocr.py /absolute/path/to/input.md --format markdown
```

需要机器可读结果时使用 `--format json`。扫描器检查数学定界符、LaTeX 环境、可疑粘连命令、逐字母算子、Pandoc 转义、Unicode 数学符号和典型 OCR 残留。

限定区间审查时缩小输出范围：

```bash
python3 /path/to/after-ocr/scripts/scan_markdown_ocr.py /absolute/path/to/input.md --start-line 1 --end-line 1000 --format markdown
```

把输出当作候选清单。逐条结合上下文确认；扫描器未命中的行仍需阅读。

### 2. 连续分段阅读

按行号连续阅读全文，每段同时检查：

- 标题、目录、定理、定义、证明、列表、引用和编号层级；
- 行内数学与显示数学边界；
- 公式中的字符、字体、上下标、重音、定界符和关系符；
- 分式、根式、积分、求和、极限、矩阵、行列式、分段函数和数组；
- 变量在相邻公式中的一致性及推导方向；
- 正文错字、断词、异常空格、标点、页眉页脚、图内文字和重复页残留；
- 图片、表格、图题和正文的对应关系。

每完成一段立即记录覆盖区间。全文审校的最后一个区间必须到达文件末行；限定区间审查必须到达任务目标末行。

### 3. 定点对照原件

有原始 PDF 或扫描图片时，优先核对：

- 置信度低或会改变数学结论的候选；
- 分母、指数、积分上下限、不等号、否定符号和矩阵结构；
- 图表附近被压平的二维内容；
- 版本间存在差异的位置。

对候选页进行截图或局部读取。默认不重新 OCR 整本 PDF；只有用户明确要求生成新 OCR 版本时才执行整本推理。

PaddleOCR-VL MCP 或同类视觉 OCR 可用时，可以对单页或局部公式图像进行第二次识别。把该输出作为辅助证据，并与扫描图、数学上下文和其他版本交叉核验。

### 4. 修改

- `仅审查记录` 和 `限定区间审查` 且用户禁止修改时，直接生成日志与待确认列表，保留源文档哈希。
- 使用 `apply_patch` 做局部、可审查的修改。
- Markdown 文档的显示数学统一使用成对 `$$`；起止定界符各占一行，除非目标渲染器明确要求其他格式。
- 保留文档中语法有效的行内数学；需要规范化时，行内使用 `$...$`，显示数学使用成对 `$$`。
- 中文或英文说明进入数学环境时使用 `\text{...}`；算子使用合适的 TeX 命令。
- 根据语义选择 `aligned`、`cases`、`array`、`matrix`、`pmatrix`、`bmatrix` 或 `vmatrix`。
- 只在证据充分时修正数学内容。低置信度条目进入待确认列表。

### 5. 验证

1. 重新运行候选扫描器并审阅新增、消失和仍保留的候选。
2. 检查所有数学定界符、`\begin`/`\end`、`\left`/`\right` 是否平衡。
3. 对修改位置读取上下文，确认没有误伤邻近公式和段落。
4. 限定区间修订前记录区间外前缀/后缀哈希；修改造成行号移动时使用稳定锚点重定位，确认目标区间外字节流未变。
5. 若项目有渲染或转换命令，运行与风险相称的构建验证。
6. 在日志中写明覆盖到末行、已对照的原件页段、未解决问题和修改总数。
7. 限定区间任务分别记录目标区间是否完整覆盖、源文件是否覆盖到末行，禁止把样本末行写成全文末行。

## 多版本和大文档

- 完全相同的哈希只审一个主副本，并记录副本映射。
- 同书不同 OCR 模型版本分别审查；版本差异可帮助定位错误，版本一致不能单独证明内容正确。
- 大文档可由多个审查者按互不重叠的连续区间分工。每个区间保留独立日志，合并时检查边界。
- 用户要求双审时，两轮不得读取彼此日志。两轮结束后再按位置合并和裁决。
- 高可靠任务优先安排独立双审。现有八个完整样本中，按位置计的两轮共同命中率为 37.1%，另有 2527 个位置仅被一轮发现。
- A 轮可按正文顺序执行结构、边界、字符、语义检查；B 轮可逆序安排连续区间，并先查公式语义和二维结构，再查正文与版面，以降低相同的注意力遗漏。
- 多个审查者分割同一轮时，区间不得重叠或留缝，统一使用该轮标识；合并前保留每个分段日志和覆盖确认。

合并双审日志时运行：

```bash
python3 /path/to/after-ocr/scripts/merge_audit_logs.py pass-a.md pass-b.md --output merged.md
```

脚本按源文件与行号聚合候选，并保留每轮原始描述。最终裁决仍需检查同一行是否包含多个独立错误。

## 交付

- 修订后的 Markdown；
- 审校日志与全文覆盖确认；
- 低置信度待确认列表；
- 验证结果和仍存在的限制。

``````

### [skills/graph-theory-paper-reading/SKILL.md](https://github.com/VeryMath/AI4Math-Paper-Reading/blob/0071be6aa2ea320f5c5232176983adb04c6e0c65/skills/graph-theory-paper-reading/SKILL.md)

``````markdown
---
name: graph-theory-paper-reading
description: 图论论文深度阅读与证明树构建。触发条件：用户上传或粘贴图论论文（PDF/Markdown/纯文本），要求深度阅读、证明树构建、主定理分析、研究综述、未来方向建议。关键词触发："图论阅读"、"证明树"、"主定理分析"、"证明大纲"、"graph theory reading"、"proof tree"、"图论论文"。PDF 文件自动通过 MinerU 转换为 Markdown 后阅读。使用场景：用户需要系统性理解一篇图论论文的核心贡献、证明框架、文献背景和未来研究方向。
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# 图论论文深度阅读与证明树构建

## 概述

本 skill 对图论论文进行**六大维度深度阅读**，以主定理为中心，逆向构建条件树，正向展望后续研究。

**输入格式**：支持 PDF、Markdown、纯文本。PDF 文件自动通过 MinerU 转换为 Markdown 后阅读（若当前环境已安装 MinerU 且 PDF 无法被直接读取）。可直接读取 PDF 时跳过转换。

**输出文件**：生成一份主报告 `.tex` 文件（文件名 `<slug>_reading.tex`），以及若干独立的证明树图片 `.tex` 文件（文件名 `<slug>_tree_<name>.tex`）。树图片使用 `standalone` 文档类单独编译为 PDF 矢量图，主报告通过 `\includegraphics` 引用之。

## 执行流程

```
论文原文 (PDF / Markdown / 纯文本)
  │
  ▼
[0] PDF 预处理：MinerU 转换为 Markdown（跳过条件见下文）
  │
  ▼
[1] 研究主题识别
  │
  ▼
[2] 主定理相关定义提取
  │
  ▼
[3] 研究综述（聚焦同类研究对象）
  │
  ▼
[4] 主定理与已知结果改进分析
  │
  ▼
[5] 证明大纲与证明树构建
  │
  ▼
[6] 未来研究方向与方法建议
  │
  ▼
[输出] .tex 文件 — 可 xelatex 编译
```

## 步骤 0：PDF 预处理（MinerU 转换）

### 跳过条件

PDF 文件在以下情况**跳过** MinerU 转换，直接阅读：
- 当前模型原生支持 PDF 输入（如可直接调用 Read 工具读取 PDF 内容）
- 用户已提供 Markdown/纯文本格式的论文内容

若模型不支持直接读取 PDF，或 Read 工具返回「不支持 PDF 输入」错误，则执行 MinerU 转换。

### MinerU 安装与使用

**检查安装**：
```bash
pip3 show mineru 2>/dev/null && echo "已安装" || echo "未安装"
```

**安装检查点**：

MinerU 是可选的重依赖。缺失时先说明用途、安装命令和环境影响，并取得用户明确
同意；不要自动安装。

```bash
pip3 install mineru
```

**转换 PDF 为 Markdown**：
```bash
# 基本用法：-p 指定 PDF，-o 指定输出目录，-m auto（自动选择解析模式）
mineru -p <论文.pdf> -o <输出目录> -m auto
```

输出目录中生成 `<pdf_basename>.md` 文件，即为转换后的 Markdown 文本。

**转换后流程**：
1. 读取生成的 `.md` 文件内容
2. 检查转换质量：公式是否正确转为 LaTeX、表格是否完整、章节结构是否保留
3. 若关键公式/表格丢失严重，标记 `[UNCERTAIN: MinerU 转换可能丢失部分内容]`，并提示用户
4. 将 PDF 文件名作为 slug 来源（去除 `.pdf` 后缀）

---

## 硬性约束

### C1 — LaTeX 符号强制要求

所有数学符号必须用 LaTeX，行内用 `$...$`，独立公式用 `$$...$$` 或 `\[...\]`。

| ❌ 禁止 | ✅ 正确 |
|---|---|
| `K1,3` / `G(n,p)` / `chi(G)` | `$K_{1,3}$` / `$G(n,p)$` / `$\chi(G)$` |
| `n >= 7` / `alpha(G)` | `$n \geqslant 7$` / `$\alpha(G)$` |

### C2 — 定理陈述必须逐字引用

记录定义、定理、引理的陈述时，必须从论文**逐字复制原文**，禁止意译、总结或简化。

### C3 — 不确定性必须显式标记

不确定时标记 `[UNCERTAIN: 原因]`，不猜测。

### C4 — 以论文原文为依据

所有分析必须基于论文原文文本，不编造数据或引用。

### C5 — LaTeX 特殊字符转义

在非数学模式的文本中，以下字符必须转义：

| 字符 | LaTeX 写法 |
|------|-----------|
| `&` | `\&` |
| `%` | `\%` |
| `#` | `\#` |
| `_` | `\_` |
| `{` | `\{` |
| `}` | `\}` |
| `~` | `\textasciitilde{}` |
| `^` | `\^{}` |

**注意**：在 `$...$` 或 `$$...$$` 或 `\[...\]` 数学环境中**不要**转义这些字符。

### C6 — 作者名中特殊字符处理

使用正确的 LaTeX 转义，例如：
- `Lužar` → `Lu\v{z}ar`
- `Mockovčiaková` → `Mockov\v{c}iakov\'{a}`
- `Soták` → `Sot\'{a}k`
- `Dvořák` → `Dvo\v{r}\'{a}k`
- `Šámal` → `\v{S}\'{a}mal`
- `Grünbaum` → `Gr\"{u}nbaum`

### C7 — 证明树节点样式规范

证明树使用 `forest` 宏包（基于 TikZ）在独立的 `standalone` 文档中渲染为矢量图。节点类型通过颜色编码突出证明结构：

| 节点类型 | 填充色 | 边框色 | 说明 |
|---------|--------|--------|------|
| `[THEOREM]` 根节点 | `fill=blue!25, draw=blue!70` | 粗边框 | 主定理，树根 |
| `[LEMMA]` | `fill=green!12, draw=green!50` | 正常 | 引理节点 |
| `[CASE A/B]` | `fill=orange!10, draw=orange!50` | 正常 | 分类讨论节点 |
| `[EXTERNAL]` | `fill=yellow!12, draw=yellow!60` | 正常 | 外部引用 |
| `[COROLLARY]` | `fill=violet!10, draw=violet!50` | 正常 | 推论节点 |
| `Step` / 构造步骤 | `fill=white, draw=black!30` | 淡黑 | 中间构造步骤 |
| `[BASE]` 叶节点 | `fill=gray!8, draw=gray!40` | 细边框，斜体 | 终止叶节点 |

**关键规则**：
- 所有节点使用简短标识符 + `content={...}` 键显式指定显示内容
- `content={...}` 内的 `[...]` 无需额外转义
- 边标签用 `edge label={node[midway,above,font=\tiny\itshape\color{gray}]{方法}}` 标注推理方法
- 树图单独保存为 `standalone` PDF，主报告通过 `\includegraphics` 引用

---

## LaTeX 文件骨架

生成的 `.tex` 文件必须**严格使用以下骨架**。`% === %` 之间的内容由各维度填充。

```latex
\documentclass[12pt,a4paper]{article}
\usepackage[UTF8]{ctex}
\usepackage{geometry}
\geometry{margin=2cm}
\usepackage{amsmath,amssymb}
\usepackage{longtable,booktabs,array}
\usepackage{hyperref}
\usepackage{enumitem}
\usepackage{graphicx}
\usepackage{titlesec}
\usepackage{xcolor}
\usepackage{framed}
\setlength{\parskip}{4pt}
\setlength{\parindent}{0pt}
\setlist{nosep}
\titleformat{\section}{\Large\bfseries}{}{0em}{}
\titleformat{\subsection}{\large\bfseries}{}{0em}{}
\titleformat{\subsubsection}{\normalsize\bfseries}{}{0em}{}
\titlespacing{\section}{0pt}{12pt}{6pt}
\titlespacing{\subsection}{0pt}{10pt}{4pt}
\titlespacing{\subsubsection}{0pt}{8pt}{2pt}
\pagestyle{empty}
\begin{document}

% === 标题块 ===
{\LARGE\bfseries <论文英文标题>}\\[4pt]
{\large --- 图论深度阅读报告}\\[8pt]
{\normalsize 论文：<作者列表 LaTeX 转义后> \textit{<论文简短标题>} <期刊/会议>, <年份>;卷:页码.}\\[2pt]
{\normalsize 分析日期：YYYY-MM-DD}\\[12pt]
\hrule

% === 维度内容 ===
<各维度输出内容>

% === 页脚 ===
\vspace{12pt}
\hrule
\vspace{8pt}
{\small 本报告由 graph-theory-paper-reading skill 生成 \hspace{1cm} 版本 1.0 \hspace{1cm} 分析日期 YYYY-MM-DD}

\end{document}
```

---

## 维度 1：研究主题识别

### 目标

用 3–5 句话概括论文的核心研究问题。

### LaTeX 输出模板

```latex
% ============ 维度 1 ============
\section*{维度 1：研究主题}

\textbf{研究对象}：<一句话，如 ``次立方图（subcubic graphs，$\Delta(G) \leqslant 3$）上的列表星边染色''>

\textbf{核心问题}：<一句话，说明本文试图解决什么问题>

\textbf{方法论标签}：<逗号分隔的方法论，如：极小反例法、反证法、Petersen 分解定理>

\textbf{核心证明技巧}：<1--2 段，从方法论标签中识别出本文最关键的 1--2 个证明技术，解释（1）该技巧在证明中扮演什么角色，（2）它的工作原理是什么，（3）它为什么是该证明中不可替代的核心。注意：不要罗列所有方法，只抓最创新或最核心的那个。>

\textbf{同类方法论文推荐}：<2--3 篇使用了相同或相似核心证明技巧的论文。每篇格式：``作者 (年份)，\textit{标题}，期刊/会议。—— 关联说明：简述该论文在哪个环节使用了相同的技巧。优先考虑论文自身引用列表中的相关文献；若没有，可从同一研究方向中寻找。若无法确定，标注 [UNCERTAIN: 需外部检索]。>

\textbf{摘要}：<3--5 句话概括论文做了什么>
```

### 辅助定位问题

1. 论文引言的第一段提出了什么未解决的问题或缺口？
2. 论文的标题和摘要中最核心的参数/对象是什么？
3. 这篇论文属于极值图论、拉姆齐理论、染色理论、结构图论、随机图论还是谱图论？

---

## 维度 2：主定理相关定义提取

### 目标

提取**与主定理直接相关**的定义，不包括论文中所有定义。判断标准：

- 主定理陈述中直接出现的术语/符号的定义 → **必须提取**
- 主定理证明过程中核心使用的定义 → **必须提取**
- 与主定理结果有直接比较关系的已知结果涉及的定义 → **建议提取**
- 仅在预备知识节中列出、主定理未使用的定义 → **不提取**

### LaTeX 输出模板

每个定义独立一个 `\subsection*{}`：

```latex
% ============ 维度 2 ============
\section*{维度 2：核心定义}

\subsection*{定义 1：<定义名称>}

\textbf{原文陈述}：
\begin{quote}
<逐字引用原文，LaTeX 格式，注意 C2>
\end{quote}

\textbf{位置}：\S X.Y

\textbf{与主定理的关系}：<1--2 句话>

\subsection*{定义 2：<定义名称>}
...
```

---

## 维度 3：研究综述（聚焦同类研究对象）

### 目标

梳理与**本文研究对象相同或高度相似**的文献发展脉络。

### 组织原则

- 以**研究对象**为线索串联文献
- 按时间顺序排列
- 每条包含：作者/年份、研究对象、核心结果、与本文的关系

### LaTeX 输出模板

```latex
% ============ 维度 3 ============
\section*{维度 3：研究综述——<本文研究对象>的发展}

\subsection*{研究脉络概要}

<2--3 句话概括从起源到本文的整体发展逻辑>

\subsection*{关键已有工作}

% 综述表：一般 4--6 篇，列宽按需调整
\begin{longtable}{|c|p{2.5cm}|p{3cm}|p{3.5cm}|p{2.5cm}|}
\hline
序号 & 工作 & 研究对象 & 核心结果 & 与本文关系 \\
\hline
1 & <作者> [X] (<年份>) & <对象> & <结果，LaTeX> & <如：本文改进对象> \\
\hline
2 & ... & ... & ... & ... \\
\hline
\end{longtable}

\subsection*{发展脉络详解}

\textbf{早期奠基（如有）}：
<简述>

\textbf{关键突破（如有）}：
<简述>

\textbf{最新进展（近 3--5 年）}：
<简述>

\textbf{本文定位}：
<2--3 句话说明本文在脉络中的位置>
```

### 补充说明

- 若论文引用文献 >15 篇，精选 5–10 篇展开
- 未被引用但与研究对象高度相关的工作，标注 `[UNCERTAIN: 外部补充，论文未引用]`

---

## 维度 4：主定理与已知结果改进分析

### 目标

1. 逐字列出所有主定理
2. 每个主定理对标 1–2 个已知结果，明确改进点

### LaTeX 输出模板

```latex
% ============ 维度 4 ============
\section*{维度 4：主定理与改进分析}

\subsection*{主定理清单}

\textbf{Theorem X.X}（逐字陈述）
\begin{quote}
<原文陈述>
\end{quote}

\subsection*{主定理 1：Theorem X.X —— 改进分析}

% 改进对比表：4 列，按需调 p{} 宽度
\begin{longtable}{|p{2.2cm}|p{4cm}|p{4cm}|p{3.3cm}|}
\hline
对比维度 & 已知结果 [标签] & 本文结果 Theorem X.X & 改进说明 \\
\hline
研究对象 & <值> & <值> & <值> \\
\hline
上界 & <值> & <值> & <值> \\
\hline
适用条件 & <值> & <值> & <值> \\
\hline
紧性 & <值> & <值> & <值> \\
\hline
\end{longtable}

\textbf{改进点总结}：
\begin{enumerate}
\item <改进点 1：具体说明改进了什么>
\item <改进点 2>
\end{enumerate}

\textbf{改进方式/技术创新}：<本文通过什么新技术或新构造实现了上述改进>
```

---

## 维度 5：证明大纲与证明树构建

### 目标

构建以主定理为**根节点**的证明树：
- 节点 = 达成某个中间结论或条件
- 边 = 推理方法（反证法、归纳法、概率方法、构造法、不等式放缩等）
- 层级 = 从根向下逐层展开

### 构建规则

1. **根节点**：主定理
2. **第一层**：能**直接推出**主定理的条件/引理。边标注推理方法
3. **第二层及以下**：类推
4. **终止叶节点**：
   - 已知结论：标注 `[KNOWN: 来源]`
   - 定义：标注 `[DEFINITION]`
   - 外部引用：标注 `[EXTERNAL: 标注]`
   - 不再展开的基底：标注 `[BASE]`

### 节点类型标注

- `[THEOREM]` / `[LEMMA]` / `[CLAIM]` / `[DEFINITION]` / `[CONSTRUCTION]` / `[KNOWN]` / `[EXTERNAL]` / `[BASE]`

### 边（推理方法）常用标注

反证法、逆否命题、直接推导、充分性方向/必要性方向、归纳法（对某参数）、概率方法（期望/存在性）、构造法、不等式放缩（具体不等式名）、分类讨论（分 N 类）、双重计数、回到定义、稳定性方法、正则引理+计数引理、贪心着色、删色缩减列表

### LaTeX 输出模板：主报告（引用树图片）

```latex
\subsection*{证明策略摘要}

<2--4 句话的意译证明策略概述>

\subsection*{共享引理（如有）}

\begin{itemize}
\item \textbf{Lemma X.Y}：被 Theorem A 和 Theorem B 共同使用
\end{itemize}

\subsection*{证明树：Theorem X.X}

% 证明树保存为独立 PDF 图片，通过 includegraphics 引用
\begin{figure}[htbp]
\centering
\includegraphics[width=\textwidth,keepaspectratio]{<slug>_tree_thmX.pdf}
\caption{Theorem X.X 的证明树}
\label{fig:proof-tree-thmX}
\end{figure}
```

### LaTeX 输出模板：独立树图片（`<slug>_tree_<name>.tex`）

每个主定理/辅助引理生成一个独立的树图文件，使用 `standalone` 文档类编译为单页 PDF 矢量图。节点通过**颜色编码**突出证明结构层次。

```latex
% 文件名：<slug>_tree_thmX.tex
\documentclass[tikz,border=8pt]{standalone}
\usepackage[UTF8]{ctex}
\usepackage{amsmath,amssymb}
\usepackage{forest}
\useforestlibrary{edges}

% ---- 节点类型样式定义 ----
\forestset{
  nodestyle/.style={draw, rounded corners, inner sep=3pt, align=left, font=\footnotesize},
  thm/.style={nodestyle, fill=blue!25, draw=blue!70, line width=0.8pt},
  lem/.style={nodestyle, fill=green!12, draw=green!50},
  case/.style={nodestyle, fill=orange!10, draw=orange!50},
  ext/.style={nodestyle, fill=yellow!12, draw=yellow!60},
  cor/.style={nodestyle, fill=violet!10, draw=violet!50},
  base/.style={nodestyle, fill=gray!8, draw=gray!40, font=\footnotesize\itshape},
  step/.style={nodestyle, fill=white, draw=black!30},
}

\begin{document}
\begin{forest}
  for tree={
    grow'=south,
    parent anchor=south,
    child anchor=north,
    l sep=4mm,
    s sep=2mm,
    edge={->, >=stealth, semithick},
  },
  [ThmX, thm, content={\textbf{[THEOREM]} Theorem X.X: <简述结论>}
    [LemY, lem, content={\textbf{[LEMMA]} Lemma X.Y\\<简述>}, edge label={node[midway,left,font=\tiny\itshape\color{gray}]{<推理方法>}}
      [Base1, base, content={\textbf{[BASE]} <简述>}, edge label={node[midway,left,font=\tiny\itshape\color{gray}]{直接推导}}
      ]
      [Ext, ext, content={\textbf{[EXTERNAL]} Theorem Z\\<简述>}, edge label={node[midway,left,font=\tiny\itshape\color{gray}]{引用}}
      ]
    ]
    [Case2, case, content={\textbf{[CASE]} <简述>}, edge label={node[midway,left,font=\tiny\itshape\color{gray}]{分类讨论}}
      [S1, step, content={Step 1: <构造步骤>}, edge label={node[midway,left,font=\tiny\itshape\color{gray}]{构造法}}
        [Base2, base, content={\textbf{[BASE]} <简述>}]
      ]
    ]
  ]
\end{forest}
\end{document}
```

### 规则

- **独立树文件**：每个证明树写为独立的 `<slug>_tree_<name>.tex`，使用 `\documentclass[tikz,border=8pt]{standalone}`
- **节点颜色编码**（见 C7 表格）：蓝=定理根、绿=引理、橙=分支条件、黄=外部引用、紫=推论、灰=终止叶（斜体）、白=中间步骤
- **树方向**：默认向下生长（`grow'=south`），适合深度嵌套的证明树；浅宽树可用 `grow'=east`
- **边标签**：推理方法用 `edge label={node[midway,left,font=\tiny\itshape\color{gray}]{方法}}`，灰色斜体，不干扰主体
- **节点标识**：使用简短 ID + `content={...}`，`content` 内 `[...]` 无需转义
- **间距**：`l sep=4mm`（层级间距）、`s sep=2mm`（兄弟间距），可按树大小微调
- **主报告引用**：`\includegraphics[width=\textwidth,keepaspectratio]{<slug>_tree_<name>.pdf}`
- 每个主定理一棵树，多主定理则多棵树 + 多份独立文件

### 多主定理情况

若证明相互独立，分别构建。共享引理另起一节。

---

## 维度 6：未来研究方向与方法建议

### 目标

基于本文结果和综述，提出**可操作**的未来研究问题。

### LaTeX 输出模板

```latex
% ============ 维度 6 ============
\section*{维度 6：未来研究方向}

\subsection*{方向 1：<问题名称>}

\textbf{问题陈述}：<1--2 句话>

\textbf{动机}：<1--2 句话>

\textbf{方法建议}：
\begin{enumerate}
\item <具体方法建议 1>
\item <具体方法建议 2>
\end{enumerate}

\textbf{同类方法参考论文}：<1--2 篇使用了本文核心技巧（维度 1 中识别的方法）的相关论文，为研究者提供方法论参考。格式：``作者 (年份)，\textit{标题}。—— 关联：简述该方法在该论文中的使用方式。若无法确定，标注 [UNCERTAIN]。>

\textbf{预期难度}：低 / 中 / 高 / 极高

\subsection*{方向 2：<问题名称>}
...
```

### 生成原则

- **不要空泛**：避免无具体目标的建议
- **基于论文自身**：优先从结论/讨论/开放问题节提取
- **基于维度 4**：从改进分析中找未覆盖的缺口
- **基于维度 3**：从已知结果的局限性中找突破方向

### 方向来源检查清单

- [ ] 论文的"结论"或"开放问题"节
- [ ] 论文中标注为"未来工作"的语句
- [ ] 主定理中未达到紧界
- [ ] 主定理的条件能否减弱
- [ ] 本文结果对更一般的图类是否成立
- [ ] 综述中已知结果的未解决问题
- [ ] 本文技术方法能否应用于其他问题

---

## 输出完成清单

- [ ] 骨架严格使用指定 preamble + 标题块（含 C6 的作者名转义）
- [ ] 研究主题清晰概括，含核心证明技巧分析 + 同类方法论文推荐（维度 1）
- [ ] 核心定义仅保留与主定理相关的（维度 2）
- [ ] 每个未来方向附「同类方法参考论文」（维度 6）
- [ ] 研究综述聚焦同类对象（维度 3）
- [ ] 每个主定理对标已知结果且明确改进点（维度 4）
- [ ] 证明树单独保存为 `<slug>_tree_<name>.tex`，使用 `standalone` 文档类（维度 5 / C7）
- [ ] 树节点使用颜色编码（`thm`/`lem`/`case`/`ext`/`base`/`step` 样式），`content={...}` 格式
- [ ] 主报告通过 `\includegraphics` 引用树图片
- [ ] 未来方向具体可操作（维度 6）
- [ ] 所有数学符号 LaTeX 格式（C1）
- [ ] 所有文本特殊字符已转义（C5）
- [ ] 定理/定义陈述逐字引用（C2）
- [ ] 不确定处已标 `[UNCERTAIN]`（C3）
- [ ] 文件以 `\end{document}` 结尾
- [ ] 文件名：主报告 `<slug>_reading.tex` + 树图 `<slug>_tree_<name>.tex`

---

## 编译指南（需告知用户）

文件生成后，**先编译树图片文件，再编译主报告**：

```bash
# 1. 编译每个独立的证明树文件为 PDF
xelatex -interaction=nonstopmode <slug>_tree_thmX.tex
xelatex -interaction=nonstopmode <slug>_tree_lemma1.tex
# ...（每个树文件各一次）

# 2. 编译主报告（引用树 PDF）
xelatex -interaction=nonstopmode <slug>_reading.tex
xelatex -interaction=nonstopmode <slug>_reading.tex
```

主报告跑两次 xelatex 以解析交叉引用和目录。若从 Markdown 源提取 \<slug\>，去掉 `.md` 后缀、保留论文标识名。

``````

### [skills/math-paper-reading/SKILL.md](https://github.com/VeryMath/AI4Math-Paper-Reading/blob/0071be6aa2ea320f5c5232176983adb04c6e0c65/skills/math-paper-reading/SKILL.md)

``````markdown
---
name: math-paper-reading
description: Read mathematical papers from their source text, using correctable structure indexes for theorem extraction, dependency analysis, proof explanations, literature queries, and reference notes.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Math Paper Reading

Start with [agent_router.md](agent_router.md) and load only the modules needed
for the user's current task. A full-paper extraction is optional for a local
question or a targeted literature query.

Resolve module references relative to this package. Read papers from their
actual supplied locations and save working outputs in the user's project;
do not treat the package's examples or reference database as user data.

## Modules

- [skill_base.md](skill_base.md): extract statements, assumptions, locations,
  and source-supported dependencies into a working JSON index.
- [skill_pathway_proof.md](skill_pathway_proof.md): compute dependencies and
  reading paths; keep confirmed, uncertain, and external edges distinct.
- [skill_paper_deep_read.md](skill_paper_deep_read.md): explain the paper and
  separate source text, additional derivations, and unresolved proof steps.
- [skill_reference_manager.md](skill_reference_manager.md): maintain reference
  metadata and user notes without treating extracted claims as verified facts.
- [skill_literature_search.md](skill_literature_search.md): build source-linked
  queries and distinguish proposed searches from retrieved evidence.

## Source and correction rules

- Use the original paper to check what its authors state, assume, and cite.
  JSON is a correctable index, not mathematical ground truth.
- Consult the relevant source passage whenever a statement, condition, or edge
  is uncertain or disputed, even when a JSON index already exists.
- Correct source-supported extraction mistakes in the current index. Explain
  the source location and the correction, then update affected reports and
  graph calculations. Do not require entity locks or a full workflow restart.
- Keep source quotations separate from interpretation and Agent-proposed
  derivations. Retain unresolved gaps and suspected author errors explicitly;
  do not silently repair a quotation or declare proof completion.
- For a confirmed dependency, `B.dependencies` containing `A` means the graph
  edge `A -> B`. Rebuild `cited_by` from these confirmed edges. Uncertain or
  external references do not contribute to confirmed internal graph degrees.
- Use available code tools or existing functions for exact graph calculations;
  do not require generating a helper script merely to proceed.
- Preserve user notes and state the checked scope. Package examples are not
  user data; graph consistency is not a proof of mathematical correctness.

``````

### [skills/paper-to-skill/SKILL.md](https://github.com/VeryMath/AI4Math-Paper-Reading/blob/0071be6aa2ea320f5c5232176983adb04c6e0c65/skills/paper-to-skill/SKILL.md)

``````markdown
---
name: paper-to-skill
description: Use when extracting reusable AI4Math research skills from papers, especially PDF-to-SkillCard workflows, paper triage, PDF preparation, proof-pattern extraction, and cross-paper SkillCard synthesis for a coding-agent-neutral paper-to-skill workflow.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Paper To Skill

This repository is a Skill-first paper-to-skill workflow package for AI4Math auto research. Codex is the reference operator, but the shared Skill layer is intended for any capable coding agent.

## Entry Point

Start user-facing paper-to-skill work from:

```text
skills/paper-to-skill-workflow/SKILL.md
```

Use `skills/registry.yaml` to inspect phase order, review gates, and optional upstream or downstream Skills.

This root `SKILL.md` is not the workflow driver. It is a compatibility entrypoint for platforms that expect one top-level Skill file.

## Operating Boundary

- Accept `paper.pdf` as the default user input; accept `paper.md` when conversion has already happened.
- Preserve the original `paper.pdf` when provided and the full converted `paper.md`.
- Do not require external LLM APIs for extraction; the active coding agent is the extraction engine.
- Keep platform-specific adapters thin and point them back to `skills/registry.yaml` and the shared `skills/` layer.
- Every accepted or review-worthy SkillCard must include `source.paper_md`, `source.start_line`, and `source.end_line`.
- Treat structured JSON, YAML, and reports as indexes or review artifacts, not replacements for the original paper.
- Use human feedback and review decisions as explicit workflow state when available.
- Record mathematical dependencies, independent verification, failure cases, and cross-problem reuse in each SkillCard. A high extraction score does not establish library readiness.

``````

### [skills/paper-to-skill/skills/cross-paper-skill-synthesizer/SKILL.md](https://github.com/VeryMath/AI4Math-Paper-Reading/blob/0071be6aa2ea320f5c5232176983adb04c6e0c65/skills/paper-to-skill/skills/cross-paper-skill-synthesizer/SKILL.md)

``````markdown
---
name: cross-paper-skill-synthesizer
description: Cluster, deduplicate, generalize, and rank proof-pattern SkillCandidates or SkillCards extracted from multiple papers. Use when a coding agent should synthesize single-paper extractions into a domain method map, merged SkillCards, and a synthesis report for an AI4Math skill library.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Cross Paper Skill Synthesizer

## Purpose

Use this skill after multiple papers have been processed by `paper-to-skill-extractor`. The goal is to build a domain method map and library-ready SkillCards, not to summarize papers.

## Inputs

Accept any mix of:

- `extractions/<paper_id>/skill_candidates.json`
- `extractions/<paper_id>/skill_cards/*.yaml`
- Paper metadata files.
- User notes about which skills should be merged or rejected.
- Optional `human_feedback_state.json` from the research project.

## Workflow

1. Load all SkillCandidates and SkillCards.
2. If `human_feedback_state.json` exists, read `focus_updates`, `negative_preferences`, `skill_decisions`, and `next_step_directives` before clustering.
3. Preserve source evidence from every paper. Do not drop line references.
4. Cluster candidates by proof pattern, intent, assumptions, inputs, outputs, and core steps.
5. Deduplicate near-identical skills while keeping all source references.
6. Generalize paper-specific notation into reusable method language.
7. Identify conflicts: incompatible assumptions, different conclusions, unsafe generalizations, or missing evidence. Compare the time interval, integration measure, theorem dependencies, and conclusion of each source explicitly.
8. Check the merged statement by a separate mathematical argument and attempt cross-problem reuse. Preserve failed attempts and unresolved conflicts; use the extraction card's verification and promotion fields.
9. Write `domain_method_map.yaml`, merged SkillCards, and `synthesis_report.md`.
10. In `synthesis_report.md`, explain which user feedback affected merge, reject, or library-readiness decisions.

## Required References

Read only as needed:

- `references/synthesis_rules.md`: clustering, merging, and safety rules.
- `references/schemas.md`: required output fields.

Use the templates:

- `assets/domain_method_map.template.yaml`
- `assets/merged_skill_card.template.yaml`

## Output Files

```text
outputs/<research_project_id>/synthesized_skills/
├── domain_method_map.yaml
├── merged_skill_cards/
│   └── <skill_name>.yaml
└── synthesis_report.md
```

## Synthesis Rules

- Never remove source evidence when merging.
- Merge only under conditions that imply every dependency of the selected proof route. When the routes need different assumptions, record separate conditional routes, or keep separate cards. A review label cannot make a false statement usable.
- Separate `ready_for_library`, `needs_human_review`, `too_specific`, `duplicate`, and `unsafe_generalization`.
- Keep rejected or unsafe clusters in the report so future reviewers understand the decision.
- Prefer fewer, stronger SkillCards over many thin variants.
- Apply user `skill_decisions` when grouping, merging, rejecting, or marking skills for revision.
- Use human focus updates to prioritize the domain method map, but keep conflicting or unsafe clusters visible instead of silently dropping them.

## Completion Check

Before finishing, confirm:

- Every merged SkillCard has source references to original `paper.md` files.
- `domain_method_map.yaml` records clusters, representative skills, and statuses.
- The report explains conflicts, risks, and human-review items.
- The merged card uses the extractor's `name`, `category`, `description`, `input`, and `output` fields; synthesis details go under `synthesis`.
- Library readiness follows `promotion`, not paper count, score, or the former label on an input card. Missing verification records keep older cards as candidates.

``````

### [skills/paper-to-skill/skills/innovation-paper-finder/SKILL.md](https://github.com/VeryMath/AI4Math-Paper-Reading/blob/0071be6aa2ea320f5c5232176983adb04c6e0c65/skills/paper-to-skill/skills/innovation-paper-finder/SKILL.md)

``````markdown
---
name: innovation-paper-finder
description: Search for papers that may provide new methods, new theory, sharper bounds, different assumptions, proof techniques, lower bounds, abstractions, or cross-domain transfers for a math research direction. Use when a coding agent should look beyond nearest-neighbor related work and generate innovation_candidates.json with reasons and risks.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Innovation Paper Finder

## Purpose

Use this skill to find papers that may create new research angles. This is not ordinary related-work retrieval. Search for transferable ideas, proof techniques, sharper assumptions, negative results, and adjacent-domain methods.

## Inputs

- `outputs/<research_project_id>/research_profile.json`
- Optional `outputs/<research_project_id>/human_feedback_state.json`
- Optional `candidate_papers.json`, seed papers, or user constraints.

## Workflow

1. Read the research profile and any existing candidate list.
2. If `human_feedback_state.json` exists, read it before selecting innovation routes. Apply `focus_updates`, `negative_preferences`, and `next_step_directives`.
3. Identify innovation routes: new proof technique, sharper bound, weaker assumption, cross-domain transfer, lower bound, alternative formulation, or new abstraction.
4. Use the active agent's available search or browsing capability for each route.
5. Prefer primary paper pages and open full text where available.
6. For each candidate, explain why it may help and what research angle it suggests.
7. Record risks such as weak relevance, high reading cost, speculative transfer, or paywalled access.
8. Write `innovation_candidates.json` using `references/schemas.md`.
9. Write `innovation_report.md` with recommended next actions, applied human feedback, and checkpoint questions.

## Required References

Read only as needed:

- `references/innovation_signals.md`: signal taxonomy and tests.
- `references/schemas.md`: required output fields.

Use the template:

- `assets/innovation_candidates.template.json`

## Output Files

```text
outputs/<research_project_id>/
├── innovation_candidates.json
└── innovation_report.md
```

## Search Rules

- Deliberately search adjacent fields, not only exact keyword neighbors.
- Include at least one route targeting assumptions and one route targeting proof techniques when possible.
- Prefer routes that match explicit user focus updates, such as proof technique, coupling, error bounds, or lower-bound directions.
- Down-rank speculative leads that match user negative preferences unless they are included as a clearly labeled contrast case.
- Keep speculative ideas, but label them as speculative.
- Do not download full text unless the user selected the paper or explicitly requested download.
- Do not bypass paywalls.

## Completion Check

Before finishing, confirm:

- `innovation_candidates.json` is valid JSON.
- Every candidate has an innovation signal, possible research angle, risk note, and recommended action.
- The report separates strong leads from speculative leads.

``````

### [skills/paper-to-skill/skills/paper-pdf-downloader/SKILL.md](https://github.com/VeryMath/AI4Math-Paper-Reading/blob/0071be6aa2ea320f5c5232176983adb04c6e0c65/skills/paper-to-skill/skills/paper-pdf-downloader/SKILL.md)

``````markdown
---
name: paper-pdf-downloader
description: Download open-access research-paper PDFs selected from reading_plan.json, candidate_papers.json, or innovation_candidates.json. Use when a coding agent should save paper.pdf, metadata.json, and a bilingual download report for confirmed paper IDs without bypassing paywalls, and before PDF-to-Markdown conversion or paper-to-skill extraction.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Paper PDF Downloader

## Purpose

Use this skill to download selected open-access paper PDFs after triage. Keep this skill narrow: `metadata + open PDF URL -> metadata.json + paper.pdf + download_report.md`.

Do not convert PDFs to Markdown here. Use `pdf-to-markdown-converter` after download.

## Inputs

Accept one or more of:

- `outputs/<research_project_id>/reading_plan.json`
- `outputs/<research_project_id>/candidate_papers.json`
- `outputs/<research_project_id>/innovation_candidates.json`
- Optional `outputs/<research_project_id>/human_feedback_state.json`
- Explicit paper IDs supplied by the user.

Default to papers in `download_queue` from `reading_plan.json` only when the user asks to download from the plan. If the user names paper IDs, download only those IDs.

## Workflow

1. Read the input plan or candidate files.
2. If `human_feedback_state.json` exists, read `paper_decisions` and `next_step_directives` before selecting downloads.
3. Resolve each requested paper ID to metadata and `pdf_url`.
4. Confirm each selected paper has an open PDF URL or user-provided local PDF.
5. Do not bypass paywalls, scrape institutional access, or use unofficial mirrors.
6. Download each open PDF into `outputs/<research_project_id>/papers/<paper_id>/paper.pdf`.
7. Write `metadata.json` beside each PDF using `references/schemas.md`.
8. Write a bilingual `download_report.md` in `outputs/<research_project_id>/`.
9. Leave Markdown conversion to `pdf-to-markdown-converter`.

## Scripted Download

Prefer the bundled script for repeatable downloads:

```bash
python skills/paper-pdf-downloader/scripts/download_papers.py \
  --project-dir outputs/<research_project_id> \
  --plan outputs/<research_project_id>/reading_plan.json \
  --paper-id <paper_id> \
  --paper-id <paper_id>
```

To download the first `N` IDs from `download_queue`:

```bash
python skills/paper-pdf-downloader/scripts/download_papers.py \
  --project-dir outputs/<research_project_id> \
  --plan outputs/<research_project_id>/reading_plan.json \
  --from-download-queue \
  --limit N
```

Use `--dry-run` to inspect selected papers without downloading.

## Required References

Read only as needed:

- `references/schemas.md`: metadata and report shape.
- `references/download_policy.md`: open-access and paywall rules.

Use the template:

- `assets/metadata.template.json`

## Output Files

```text
outputs/<research_project_id>/
├── papers/
│   └── <paper_id>/
│       ├── metadata.json
│       └── paper.pdf
└── download_report.md
```

## Download Rules

- Only download when `pdf_url` is openly accessible or the user supplied a local PDF.
- Record `source_url`, `pdf_url`, `downloaded_at`, `status`, and any warnings.
- If the URL does not return PDF bytes, mark the paper as `failed` and explain why.
- Preserve existing `paper.pdf` unless the user explicitly asks to overwrite; use the script's default skip behavior.
- Do not download every candidate by default. Download only confirmed paper IDs or the confirmed `download_queue`.
- Do not download papers marked `skip` or `do_not_download` in `human_feedback_state.json` unless the user explicitly overrides that decision.
- Papers marked `download` or `must_read` by the user may be selected when they also have an open PDF URL or user-provided local PDF.

## Completion Check

Before finishing, confirm:

- Each requested paper has a `metadata.json`.
- Each successful download has a non-empty `paper.pdf` with a PDF header.
- `download_report.md` is bilingual Chinese-English.
- Failed or skipped papers are recorded explicitly.

``````

### [skills/paper-to-skill/skills/paper-to-skill-extractor/SKILL.md](https://github.com/VeryMath/AI4Math-Paper-Reading/blob/0071be6aa2ea320f5c5232176983adb04c6e0c65/skills/paper-to-skill/skills/paper-to-skill-extractor/SKILL.md)

``````markdown
---
name: paper-to-skill-extractor
description: Extract reusable mathematical research skills from Markdown papers, especially proof-pattern skills such as descent lemmas, inequality relaxations, telescoping bounds, error decompositions, Lyapunov arguments, concentration bounds, Galerkin/Cea arguments, Aubin-Nitsche duality, and Lax-Milgram well-posedness. Use when a coding agent is asked to turn a math paper, proof, theorem section, convergence analysis, stability analysis, or error analysis into SkillCandidate JSON, SkillCard YAML, or a paper-to-skill report without relying on external LLM APIs.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Paper To Skill Extractor

## Overview

Use this skill to extract reusable mathematical research methods from papers. Do not summarize the paper. Extract transferable methods that an agent could later call on a different research task.

## Inputs

Accept:

- A Markdown paper such as `paper.md`.
- Optional `human_feedback_state.json` from the same research project.

## Workflow

1. Preserve the input paper exactly as `paper.md` in the output directory when writing artifacts.
2. If `human_feedback_state.json` exists, read `focus_updates`, `negative_preferences`, `skill_decisions`, and `next_step_directives` before selecting evidence spans.
3. Read the full paper or the user-specified section. Track 1-based line numbers from the Markdown source.
4. Identify high-value evidence spans: theorem statements, lemmas, propositions, assumptions, proofs, convergence analysis, stability analysis, error analysis, generalization bounds, lower bounds, and appendix proofs.
5. For each span, decide whether it contains a reusable `proof_pattern`. Reject paper-specific conclusions, background exposition, related work, and experiment results.
6. Extract `SkillCandidate` objects with source evidence, reusable intent, inputs, outputs, assumptions, core steps, trigger keywords, limitations, score, and confidence.
7. Generalize away paper-specific names such as "our algorithm", "Assumption 2", "Theorem 3", and local notation while preserving necessary mathematical conditions.
8. Name the mathematical dependencies, state their conditions, and distinguish those established in the source from those still unchecked. Score each candidate with the rubric; `accepted_candidate` means extraction quality, not verified correctness.
9. Write one Skill Card YAML per accepted or review-worthy candidate, plus `skill_candidates.json` and `report.md`.
10. In `report.md`, explain how human feedback changed evidence selection, scoring, or rejection decisions.
11. Check the proposed statement by a separate derivation, formal proof, or analytic solution. Record the method, result, evidence, and its exact scope; a second paraphrase or YAML parse is not independent mathematical verification.
12. Attempt reuse on a problem with a changed equation, distribution, or target. Check every assumption again and record adaptations, result, and a failure or rejected application. Use `not_run` for work not done.
13. Apply the promotion criteria in `references/quality_rubric.md`. Keep source line references and verification status in the card and report.

## Required References

Read these only as needed:

- `references/extraction_protocol.md`: detailed extraction workflow and rejection rules.
- `references/proof_pattern_taxonomy.md`: first-pass taxonomy of proof patterns and trigger cues.
- `references/quality_rubric.md`: scoring formula and status thresholds.
- `references/schemas.md`: required output fields.

## Output Files

Use this structure unless the user specifies another output directory:

```text
outputs/<paper_id>/
├── paper.md
├── skill_candidates.json
├── skill_cards/
│   └── <skill_name>.yaml
└── report.md
```

Use the templates in `assets/` for artifact shape:

- `assets/skill_candidate_template.yaml`
- `assets/skill_card_template.yaml`
- `assets/report_template.md`

## Extraction Rules

Only extract a method when it satisfies all of these:

- It can transfer to another paper, proof, or math research task.
- It has clear inputs and outputs.
- It has identifiable assumptions or applicability conditions.
- It has operational core steps that an agent could follow.
- It can be tested, checked, or reviewed.

Do not extract:

- A theorem result that is only true for this paper's model.
- A broad contribution statement without operational steps.
- Literature review, background motivation, implementation notes, or experiments.
- A proof step whose missing assumptions make it mathematically unsafe unless it is marked `needs_review`.

When `human_feedback_state.json` exists:

- Prioritize proof patterns named in `focus_updates` or `next_step_directives`.
- Down-rank candidates that match `negative_preferences`.
- Apply user `skill_decisions` such as `accept`, `revise`, `reject`, or `merge` when re-running extraction.
- Never accept an unsafe generalization only because the user expressed interest; mark it `needs_review`.

## Completion Check

Before finishing, confirm:

- `paper.md` is preserved.
- `skill_candidates.json` is valid JSON.
- Each Skill Card has `source.paper_md`, `source.start_line`, and `source.end_line`.
- The report separates accepted, needs-review, and rejected candidates.
- At least one note explains any mathematical risk or uncertainty.
- Every card has `mathematical_dependencies`, `independent_verification`, `failure_cases`, `cross_problem_reuse`, and `promotion`; incomplete work is recorded explicitly.
- Source checking, independent mathematical checking, reuse, and library readiness are reported separately.

``````

### [skills/paper-to-skill/skills/paper-to-skill-workflow/SKILL.md](https://github.com/VeryMath/AI4Math-Paper-Reading/blob/0071be6aa2ea320f5c5232176983adb04c6e0c65/skills/paper-to-skill/skills/paper-to-skill-workflow/SKILL.md)

``````markdown
---
name: paper-to-skill-workflow
description: Run the complete AI4Math paper-to-skill workflow from a user-provided PDF or Markdown paper. Use when a coding agent should preserve the original paper, convert PDF to paper.md when needed, extract proof-pattern SkillCandidates and SkillCards with line evidence, and optionally route reviewed cards into cross-paper synthesis.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Paper To Skill Workflow

## Purpose

Use this skill as the default user-facing entrypoint. A user should be able to provide a `paper.pdf` and an output directory, then receive reusable `proof_pattern` SkillCandidates, SkillCards, and a review report.

If the user already provides `paper.md`, skip conversion and run extraction directly. Still keep the workflow-level artifact structure.

## Inputs

Accept:

- `paper.pdf` as the primary user input.
- `paper.md` when the paper has already been converted.
- Optional `metadata.json`.
- Optional `human_feedback_state.json`.
- Optional output directory such as `outputs/<research_project_id>/papers/<paper_id>/`.

## Default Flow

```text
paper.pdf
  -> pdf-to-markdown-converter
  -> paper.md
  -> paper-to-skill-extractor
  -> skill_candidates.json + skill_cards/*.yaml + report.md
```

For already-converted papers:

```text
paper.md
  -> paper-to-skill-extractor
  -> skill_candidates.json + skill_cards/*.yaml + report.md
```

## Workflow

1. Choose or create an output paper directory. Prefer `outputs/<research_project_id>/papers/<paper_id>/` when the user is running a project, otherwise use a clear local output folder derived from the input filename.
2. Preserve the original `paper.pdf` when a PDF is provided.
3. If the input is PDF, use `pdf-to-markdown-converter` to create `paper.md`, `mineru/`, and `conversion_report.json`.
4. Treat the full `paper.md` as the source for line-referenced extraction evidence.
5. If `human_feedback_state.json` exists, pass it through to the extraction step.
6. Use `paper-to-skill-extractor` to produce `skill_candidates.json`, `skill_cards/*.yaml`, and `report.md`.
7. In the final response, report source checking, independent mathematics, reuse, and promotion separately. Missing verification fields in an older card mean unchecked; a high extraction score does not imply readiness.
8. If the user asks to synthesize across papers, route accepted or review-worthy SkillCards to `cross-paper-skill-synthesizer`.

## Review Gates

- Ask before downloading PDFs from the network.
- Ask before installing or changing dependencies for PDF conversion.
- Ask before accepting unsafe mathematical generalizations.
- Ask before merging or generalizing SkillCards across papers.

## Completion Check

Before finishing, confirm:

- The original `paper.pdf` is preserved when provided.
- The full `paper.md` exists.
- `skill_candidates.json` is valid JSON.
- Each accepted or review-worthy SkillCard has `source.paper_md`, `source.start_line`, and `source.end_line`.
- `report.md` separates accepted, needs-review, and rejected candidates.

``````

### [skills/paper-to-skill/skills/paper-triage-ranker/SKILL.md](https://github.com/VeryMath/AI4Math-Paper-Reading/blob/0071be6aa2ea320f5c5232176983adb04c6e0c65/skills/paper-to-skill/skills/paper-triage-ranker/SKILL.md)

``````markdown
---
name: paper-triage-ranker
description: Rank candidate research papers into must_read, should_read, maybe_read, and skip groups for a paper-to-skill workflow. Use when a coding agent should combine related-paper and innovation candidates, judge relevance, novelty, proof-pattern value, reading cost, access status, and produce a reading_plan.json with user confirmation checkpoints.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Paper Triage Ranker

## Purpose

Use this skill to turn candidate paper lists into a reading plan. The output should tell the user what to read first and why, especially for downstream proof-pattern extraction.

## Inputs

- `candidate_papers.json`
- `innovation_candidates.json`
- Optional `research_profile.json`
- Optional `human_feedback_state.json`
- Optional user constraints such as time budget or target research question.

## Workflow

1. Load all candidate lists and merge duplicate papers by title, URL, DOI, or arXiv ID.
2. If `human_feedback_state.json` exists, read it before scoring. Apply `focus_updates`, `negative_preferences`, `paper_decisions`, and `next_step_directives`.
3. Score each paper for relevance, innovation potential, proof-pattern value, positioning value, reading cost, and access status.
4. Assign each paper to `must_read`, `should_read`, `maybe_read`, or `skip`.
5. For `must_read` and `should_read`, specify what to inspect: abstract, intro, theorem statements, proofs, experiments, related work, or appendices.
6. Mark whether download and Markdown conversion are recommended.
7. Write `reading_plan.json` using `references/schemas.md`.
8. Write `triage_report.md` with a concise reading sequence, applied human feedback, and checkpoint questions.

## Required References

Read only as needed:

- `references/ranking_rubric.md`: scoring and group assignment guidance.
- `references/schemas.md`: required output fields.

Use the template:

- `assets/reading_plan.template.json`

## Output Files

```text
outputs/<research_project_id>/
├── reading_plan.json
└── triage_report.md
```

## Triage Rules

- Prefer papers that may produce reusable proof-pattern SkillCards.
- Do not let recency dominate if an older paper contains the core theorem or proof method.
- Down-rank papers that are only benchmark or generic background unless positioning requires them.
- Separate reading priority from download status.
- User `paper_decisions` override default ranking unless doing so would violate access or paywall rules; explain any conflict in `triage_report.md`.
- Increase the weight of papers matching user focus updates, especially proof-pattern value when the feedback asks for reusable methods.
- Down-rank papers matching negative preferences, such as pure empirical benchmarks, unless needed for positioning.
- Ask for user confirmation before downloading, converting, or extracting from multiple papers.

## Completion Check

Before finishing, confirm:

- `reading_plan.json` is valid JSON.
- Every candidate is assigned to exactly one group.
- `must_read` and `should_read` entries include reading focus and extraction recommendation.
- The report includes the user checkpoint for final paper selection.

``````

### [skills/paper-to-skill/skills/pdf-to-markdown-converter/SKILL.md](https://github.com/VeryMath/AI4Math-Paper-Reading/blob/0071be6aa2ea320f5c5232176983adb04c6e0c65/skills/paper-to-skill/skills/pdf-to-markdown-converter/SKILL.md)

``````markdown
---
name: pdf-to-markdown-converter
description: Convert local PDF papers to Markdown using a self-contained MinerU workflow. Use when a coding agent is asked to turn a PDF into a .md file, prepare Markdown input for paper-to-skill extraction, configure MinerU PDF conversion, create or reuse the ai4math Conda environment, or run PDF-to-Markdown preprocessing. The skill installs dependencies into the named Conda environment ai4math, creates .env in the current working directory, prompts interactively for MINERU_API_TOKEN when missing, and writes Markdown output in the current folder by default.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Pdf To Markdown Converter

## Overview

Use this skill to convert a local PDF into Markdown before paper-to-skill extraction. Keep this skill focused on preprocessing only: `PDF -> Markdown`.

If the project contains `human_feedback_state.json`, preserve it beside the converted paper artifacts or keep its path visible in the conversion report. The converter does not interpret research feedback, but it should not break the feedback chain for downstream extraction.

## Workflow

1. Work from the directory where the user wants `.env` and Markdown output.
2. Run the bootstrap script with the target PDF:

```bash
python skills/pdf-to-markdown-converter/scripts/bootstrap_pdf_to_markdown.py input.pdf
```

3. If `MINERU_API_TOKEN` is missing, let the script prompt for it interactively. Do not ask the user to paste API keys into chat unless they explicitly choose to.
4. By default, the script writes a complete conversion folder:

```text
./<input-pdf-stem>_converted/
├── paper.md
├── mineru/
└── conversion_report.json
```

5. For a custom output name:

```bash
python skills/pdf-to-markdown-converter/scripts/bootstrap_pdf_to_markdown.py input.pdf --out paper.md
```

6. For a custom MinerU artifacts folder:

```bash
python skills/pdf-to-markdown-converter/scripts/bootstrap_pdf_to_markdown.py input.pdf --out paper.md --artifacts-dir paper_mineru
```

7. For a batch of PDFs, pass one or more PDF files or directories with `--batch`:

```bash
python skills/pdf-to-markdown-converter/scripts/bootstrap_pdf_to_markdown.py papers/ --batch
```

Batch output is grouped by PDF stem:

```text
./outputs_markdown/<input-pdf-stem>/
├── paper.md
├── mineru/
└── conversion_report.json
```

8. If conversion is part of an `outputs/<research_project_id>/` workflow and `human_feedback_state.json` exists, leave it unchanged and mention its path in the handoff to `paper-to-skill-extractor`.

## What The Bootstrap Does

- Creates or reuses the named Conda environment `ai4math`.
- Installs bundled requirements into `ai4math`.
- Creates or updates `.env` in the current working directory.
- Preserves existing `.env` values and never overwrites an existing `MINERU_API_TOKEN`.
- Runs the bundled MinerU converter.
- Writes Markdown output in a grouped conversion folder by default.
- Extracts and saves the complete MinerU result ZIP as `mineru/` in the conversion folder.
- Writes `conversion_report.json` with input/output paths, converter metadata, Markdown character count, status, and smoke-check warnings.

## Resources

- `scripts/bootstrap_pdf_to_markdown.py`: stdlib-only setup and runner.
- `scripts/pdf_to_markdown.py`: MinerU PDF-to-Markdown converter.
- `scripts/requirements.txt`: runtime dependencies installed into Conda env `ai4math`.
- `references/usage.md`: detailed command and environment behavior.

## Completion Check

Before finishing a conversion task, confirm:

- Conda environment `ai4math` exists.
- `.env` exists and contains `MINERU_API_TOKEN` or the shell provided it.
- Markdown output file exists in the grouped conversion folder or the requested `--out` path.
- Markdown output is non-empty.
- MinerU artifacts folder exists and contains the extracted result files.
- `conversion_report.json` exists and records any smoke-check warnings.

``````

### [skills/paper-to-skill/skills/related-paper-retriever/SKILL.md](https://github.com/VeryMath/AI4Math-Paper-Reading/blob/0071be6aa2ea320f5c5232176983adb04c6e0c65/skills/paper-to-skill/skills/related-paper-retriever/SKILL.md)

``````markdown
---
name: related-paper-retriever
description: Retrieve and structure related math research papers from a research profile using the active agent's available search or browsing capability. Use when a coding agent should find same-problem, same-method, direct-extension, theoretical-background, or benchmark papers, record metadata and relevance reasons, and avoid building a custom retriever or crawler.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Related Paper Retriever

## Purpose

Use this skill to find related papers for a research profile. The skill does not implement a search engine. It instructs the active coding agent how to search, judge relevance, and write structured candidate-paper artifacts.

## Inputs

- `outputs/<research_project_id>/research_profile.json`
- Optional `outputs/<research_project_id>/human_feedback_state.json`
- Optional seed paper metadata, user notes, or existing candidate lists.

## Workflow

1. Read `research_profile.json`.
2. If `human_feedback_state.json` exists, read it before generating queries. Apply `focus_updates`, `negative_preferences`, `paper_decisions`, and `next_step_directives`.
3. Generate or refine search queries across problem, method, theorem, assumption, application, author, and citation routes.
4. Use the active agent's available search or browsing capability when retrieval is needed.
5. Prefer primary paper pages, arXiv, OpenReview, conference pages, author pages, and official PDFs.
6. For each candidate, record metadata, URL, PDF URL if openly available, relation type, relevance reason, and reading priority hint.
7. Do not download by default. Mark whether an open PDF was found or whether user-provided PDF access is needed.
8. Write `candidate_papers.json` using `references/schemas.md`.
9. Write `retrieval_report.md` summarizing query routes, coverage gaps, applied human feedback, and checkpoint questions.

## Required References

Read only as needed:

- `references/search_strategy.md`: query routes and relevance tests.
- `references/schemas.md`: required output fields.

Use the template:

- `assets/candidate_papers.template.json`

## Output Files

```text
outputs/<research_project_id>/
├── candidate_papers.json
└── retrieval_report.md
```

## Retrieval Rules

- Search for papers, not blog posts, unless the blog post points to a paper.
- Prioritize primary sources over secondary summaries.
- Treat search results as candidates until triage.
- Record why each paper is related; do not rely only on keyword overlap.
- Up-rank papers matching human `focus_updates` and down-rank papers matching `negative_preferences`.
- Do not re-suggest papers that the user marked `skip` or `do_not_download` unless there is a new reason and the report says so.
- Do not bypass paywalls.
- Download full text only if the user has selected the paper or explicitly requested download, the PDF is openly accessible or user-provided, and the source URL can be recorded.

## Completion Check

Before finishing, confirm:

- `candidate_papers.json` is valid JSON.
- Each candidate has title, year, URL or source note, relation type, relevance reason, and priority hint.
- Download status is explicit for every candidate.
- The report includes unresolved coverage gaps and a user checkpoint.

``````

### [skills/paper-to-skill/skills/seed-paper-profiler/SKILL.md](https://github.com/VeryMath/AI4Math-Paper-Reading/blob/0071be6aa2ea320f5c5232176983adb04c6e0c65/skills/paper-to-skill/skills/seed-paper-profiler/SKILL.md)

``````markdown
---
name: seed-paper-profiler
description: Build a research-interest profile from a small set of seed math papers, abstracts, or user notes. Use when a coding agent should infer the user's target domain, core problems, methods, assumptions, proof patterns, technical keywords, negative preferences, and search directions before related-paper retrieval or paper-to-skill extraction.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Seed Paper Profiler

## Purpose

Use this skill to turn a few seed papers into a research-interest profile. Do not summarize the papers as the final product. Extract a profile that can drive retrieval, triage, and later proof-pattern skill mining.

## Inputs

Accept any mix of:

- Markdown papers such as `paper.md`.
- Abstracts, introductions, theorem statements, or user notes.
- Existing extraction reports or SkillCards from seed papers.
- Optional `outputs/<research_project_id>/human_feedback_state.json` if the user has already corrected or narrowed the research direction.

When a full `paper.md` is available, preserve source line references for claims used in the profile.

## Workflow

1. Create or reuse `outputs/<research_project_id>/`.
2. Preserve seed inputs under `seed_papers/` when writing artifacts.
3. Read each seed paper for problem setting, mathematical objects, assumptions, methods, proof patterns, evaluation criteria, and open questions.
4. Separate stable interests from one-paper accidents. Mark uncertain inferences as hypotheses.
5. Extract positive interests and negative preferences. Negative preferences include topics the user likely does not want to pursue.
6. Generate search directions covering problem, method, theorem, assumption, application, and adjacent-domain routes.
7. If `human_feedback_state.json` exists, apply its `focus_updates`, `negative_preferences`, and `next_step_directives` before finalizing the profile.
8. Write `research_profile.json` using the schema in `references/schemas.md`.
9. Write `profile_review.md` with a short checkpoint asking the user to confirm, remove, or emphasize directions.
10. When the user provides profile feedback, create or update `human_feedback_state.json` so later Skills can read the correction.

## Language Policy

For this project, default to bilingual Chinese-English output for user-facing content.

- Write `profile_review.md` in Chinese and English. Use paired sections or paired bullets with `中文:` and `English:`.
- When replying to the user after running the skill, summarize results in Chinese and English.
- Keep JSON keys and enum values in English for machine readability.
- For JSON natural-language fields, English is acceptable, but include `checkpoint_questions_bilingual` when asking the user to confirm the profile.
- Do not translate mathematical terms mechanically when a standard English term is clearer; pair it with a concise Chinese explanation when useful.

## Required References

Read only as needed:

- `references/schemas.md`: required output fields.

Use the template:

- `assets/research_profile.template.json`

## Output Files

```text
outputs/<research_project_id>/
├── seed_papers/
├── human_feedback_state.json
├── research_profile.json
└── profile_review.md
```

## Profiling Rules

- Prefer reusable research intent over paper-specific details.
- Track evidence for important claims when source lines are available.
- Keep `user_interest_hypotheses` explicit; do not present guesses as facts.
- Generate queries that can be used by the active agent's search or browsing tools.
- Include `checkpoint_questions` that help the user correct the direction before retrieval begins.
- Treat `research_profile.json` as the active agent's current interpretation and `human_feedback_state.json` as the user's correction layer.
- Suggested profile feedback should be concrete enough to affect retrieval, such as focus updates, down-ranked topics, or next-step directives.

## Completion Check

Before finishing, confirm:

- `research_profile.json` is valid JSON.
- It includes domain, core problems, methods, assumptions, proof patterns, keywords, search queries, checkpoint questions, and bilingual checkpoint questions.
- `profile_review.md` is bilingual Chinese-English.
- Every high-confidence profile item has either source evidence or a clear note that it came from user-provided context.

``````

## Writing

MIT License

Copyright (c) 2026 VeryMath

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.


### [SKILL.md](https://github.com/VeryMath/AI4Math-Writing/blob/f92a6a12b1e012b5406f72e3190af80089a8c3d1/SKILL.md)

``````markdown
---
name: ai4math-writing
description: Route AI4Math mathematical writing and presentation tasks to the bundled skill packages.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# AI4Math Writing

Use this repository as a routing layer for source-grounded mathematical paper
writing workflows.

## Packages

- `skills/paper-writing/`: draft, revise, structure, and audit mathematical
  paper text from provided notes, proofs, experiment logs, references, and
  reviewer feedback. Read `SKILL.md` and `README.md` before use.
- `skills/math-beamer/`: build source-grounded mathematical presentations,
  select a reviewed starter pack, compile it, inspect layout, and maintain a
  slide-to-source ledger.

Prefer package-local instructions over this router when running a concrete
workflow.

``````

### [skills/math-beamer/SKILL.md](https://github.com/VeryMath/AI4Math-Writing/blob/f92a6a12b1e012b5406f72e3190af80089a8c3d1/skills/math-beamer/SKILL.md)

``````markdown
---
name: math-beamer
description: Use when creating, revising, or auditing source-grounded mathematical Beamer slide decks from papers, notes, proofs, lectures, experiments, or existing LaTeX slides across pure mathematics, applied mathematics, computational mathematics, statistics, optimization, geometry, topology, algebra, number theory, combinatorics, graph theory, logic, foundations, category theory, analysis, PDEs, dynamical systems, control theory, information theory, coding theory, cryptography, and teaching contexts.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Math Beamer

Build and audit mathematical Beamer decks that are meant to be presented,
compiled, and traced back to source material. This skill covers mathematical
slide structure, not generic slide decoration.

## Use When

Use this skill when the user wants to:

- turn a mathematical paper, lecture note, proof sketch, experiment log, or
  theorem outline into a Beamer deck;
- revise an existing `.tex` Beamer project for mathematical clarity,
  source-grounded claims, or build reliability;
- select a reusable template for a seminar, reading group, defense, course,
  workshop, poster, or domain-specific math talk;
- audit theorem/proof/algorithm/formula/figure slides for notation,
  assumptions, overclaiming, and layout risks;
- build a Chinese, English, or bilingual mathematics deck with reproducible
  LaTeX commands.

Do not use this skill to invent results, prove unverified theorems, fabricate
citations, or make institutional-branded templates public without checking
license and logo rights.

## Inputs

- Required: presentation goal, source packet, target audience, language, talk
  duration or slide count, and preferred output folder.
- Optional: existing Beamer source, bibliography, figures, data files,
  institutional style constraints, template choice, handout/poster mode,
  speaker notes, and compile command.

If the source packet is missing, produce a source request or an outline of
needed evidence. Do not produce a full deck with unsupported claims.

## Guided Interaction Contract

Default to guided mode unless the user explicitly requests autonomous
execution or has already supplied an approved brief, template, outline, and
sample direction.

- Work on one stage at a time. Ask only for decisions needed by the current
  stage.
- End every guided response with a checkpoint containing:
  - current stage;
  - what was completed;
  - the decision needed from the user;
  - available responses: `approve`, `revise`, `reject`, `skip`, or `stop`;
  - what will happen after approval.
- Do not interpret silence, a new attachment, or a general acknowledgement as
  approval for a later stage.
- A user may combine stages only by explicitly providing the decisions for
  each skipped checkpoint.

The following gates are mandatory in guided mode:

1. **Brief gate**: confirm audience, language, duration, purpose, source of
   truth, and output form.
2. **Style gate**: show two or three suitable template candidates with cover
   and content previews; wait for the user to choose one.
3. **Outline gate**: present the talk thesis, section map, and slide budget;
   wait for approval or revision.
4. **Sample gate**: compile representative pages as described in Stage 4,
   keeping the selected template's page types. Compare them with the selected
   previews, then show the result for approval of typography, density, and
   formula treatment within that template.

Do not build the full deck before all four gates have been approved or
explicitly skipped.

For the first response:

1. inspect the available source packet;
2. report the source inventory, likely mathematical genre, and missing
   evidence;
3. ask only for missing brief-gate decisions;
4. state the next checkpoint.

Do not select a final template, write a full outline, or generate a full deck
in the first response unless the user explicitly requests autonomous execution.

## Outputs

- Beamer source tree, usually `main.tex` plus figures, bibliography, and local
  style files when needed.
- PDF build output when compilation is approved and tools are available.
- `slide-source-ledger.md` mapping slide claims, theorem statements, formulas,
  algorithms, figures, and numeric results to sources.
- Build and layout report covering command, engine, warnings, errors,
  references, citations, missing assets, fonts, and overfull boxes.
- Revision notes that distinguish mathematical meaning risks from mechanical
  layout fixes.

## Source Attribution

- Keep all slide-to-source mappings in `slide-source-ledger.md`, including
  theorem statements, formulas, figures, and numerical results.
- By default, do not add `Source: ...` or `来源：……` lines at the bottom of
  each slide, source footnotes, or repeated source bars. Do not turn ledger
  entries into visible slide text.
- Treat source placeholders in starter templates as prompts for the ledger;
  omit those placeholders from the rendered slides. Preserve the template's
  title, author, and page-number footer without adding source text.
- Add visible source citations only when the user explicitly requests them.
  Keep the ledger complete when visible citations are requested as well.

## Template Selection

Start from `templates/preview-gallery.md`, then confirm metadata in
`templates/catalog.yaml`. Inspect both the cover and first-content preview.
Filter the catalog to two or three candidates and present each candidate with:

- template name and preview paths;
- visual character and mathematical genre fit;
- strengths, density risks, language, and build engine;
- a recommendation without silently making the final choice.

Wait for the style-gate decision before drafting the outline. Select the
smallest template that matches the mathematical genre:

| Need | Template family |
| --- | --- |
| General seminar | `seminar-minimal-en`, `seminar-minimal-zh` |
| Theorem-heavy talk | `theorem-proof-talk` |
| Paper reading group | `reading-group-paper` |
| Optimization | `optimization-talk` |
| Numerical analysis / scientific computing | `numerical-analysis-talk` |
| Algorithms / complexity | `algorithm-talk` |
| Probability / statistics | `probability-statistics-talk` |
| Geometry / topology | `geometry-topology-talk` |
| Algebra / number theory | `algebra-number-theory-talk` |
| Combinatorics / graph theory | `combinatorics-graph-talk` |
| Logic / foundations / category theory | `logic-foundations-category-talk` |
| Core analysis | `analysis-core-talk` |
| PDE | `pde-analysis-talk` |
| Dynamical systems | `dynamical-systems-talk` |
| Control systems | `control-systems-talk` |
| Information / coding / cryptography | `information-coding-crypto-talk` |
| Experiment or data report | `data-experiment-results` |
| Chinese course lecture | `course-lecture-zh` |
| Thesis defense | `thesis-defense` |
| Workshop tutorial | `workshop-tutorial` |
| Backup-heavy research talk | `backup-heavy-talk` |
| Poster | `beamerposter-a0` |

Institutional or downloaded templates are references until their license,
branding, personal data, and build status are checked.

## Preserve The Selected Template

The selected template defines the deck's layout as well as its colors. Apply
these rules in guided mode, autonomous mode, and later revisions. Skipping a
checkpoint does not discard an existing template choice.

- Record the selected template name, source path, cover/content previews, and
  explicitly requested style changes in the existing brief or source packet.
  Reuse that choice when continuing the work.
- Read the recorded template source and its local style files. For bundled
  templates, the entry point is `templates/packs/<name>/main.tex`; for supplied
  templates, use their actual entry point. Start the deck from those sources;
  replace the title, author, date, sections, and frame contents while retaining
  the template setup and layout commands. For an existing deck, continue from
  its source and approved style changes.
- Preserve the theme, color and font settings, aspect ratio, margins, cover
  structure, frame-title treatment, headline, footline, navigation, and block
  styles. Keep the existing title-page mechanism, such as `\titlepage`.
  Content may use suitable text, formulas, figures, tables, or columns within
  that framework. Matching the palette alone is not template reuse.
- Treat requests to polish or improve layout as content adjustments within
  the selected framework. Resolve overflow through shorter wording, formula
  line breaks, or additional frames while preserving mathematical meaning.
  Do not replace the cover, override template elements, or shrink global fonts
  to make the content fit.
- If the user explicitly requests a style change, apply that change and retain
  the other template elements. If proposing a redesign, show the specific
  change for the user's decision before applying it. General approval of an
  outline or sample does not permit further template changes.
- If the corresponding source is unavailable, state that limitation before
  reconstructing a layout; do not describe a reconstruction as reuse of the
  selected template.

Compare rendered samples and the final deck with the selected previews and
approved samples using `references/build-and-layout-audit.md`. Correct
unrequested style changes before delivery.

## Guided Workflow

### Stage 0: Source Intake

Inspect the source packet and identify the mathematical genre: theorem, proof,
algorithm, computation, experiment, survey, lecture, defense, or poster.
Separate confirmed sources from missing or conflicting evidence.

### Stage 1: Brief Gate

Confirm audience, language, duration or slide count, presentation purpose,
authoritative source, output folder, build permission, and institutional
branding constraints. Recommend sensible defaults, but wait for approval.

### Stage 2: Style Gate

Show two or three template candidates from the preview gallery. Explain the
tradeoffs and wait for the user to select or revise the shortlist.
If the user has already selected a template, carry that choice forward without
asking them to select it again. Record it as described above.

### Stage 3: Outline Gate

Create a talk thesis, section map, and slide budget. Keep most talks to two to
four main sections unless the user requests a long lecture. Identify the role
of each planned theorem, proof, algorithm, figure, or experiment frame. Wait
for approval.

### Stage 4: Sample Gate

Draft and compile at least one content-dense mathematical frame from the
selected template's source, plus its cover with actual metadata when the
template has a cover. For a single-page poster, use the compiled poster page.
Compare the rendered pages with the selected previews before showing them.
Keep the template's typography, colors, and page structure; review density,
notation, and formula treatment within that layout. Wait for sample approval.

### Stage 5: Full Deck

Extend the approved sample source into the full deck, retaining the selected
template and explicit style changes. Build from source-grounded claims.
Preserve assumptions, domains, quantifiers, theorem status, proof status,
citations, and numeric results.
Write or update `slide-source-ledger.md` while drafting, not after the fact.
Apply the **Source Attribution** defaults when deciding what appears on slides.

### Stage 6: Build And Audit

Compile with the appropriate engine:
   - English default: `latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex`
   - Chinese or mixed CJK default:
     `latexmk -xelatex -interaction=nonstopmode -halt-on-error main.tex`

Audit the log, PDF, references, citations, figures, fonts, overfull boxes,
navigation, and frame density. Compare representative rendered pages with the
selected template and approved samples, including the cover when present.
Restore any unrequested template changes, including overrides introduced while
fixing layout. Report any change that could affect mathematical meaning.

### Stage 7: Delivery

Return the deck, evidence ledger, build report, unresolved risks, and focused
revision options.

## Mathematical Coverage Rules

- Pure mathematics: separate definitions, examples, theorem statements,
  proof ideas, key lemmas, proof sketches, and limitations.
- Algebra and number theory: track notation, object categories, field/ring
  assumptions, examples, and dependency diagrams.
- Geometry and topology: prefer diagrams and local-to-global structure maps;
  record conventions for orientation, metrics, charts, homology, or bundles.
- Core analysis: preserve spaces, norms, operators, constants, convergence
  modes, regularity, limiting arguments, and counterexamples.
- PDE: preserve function spaces, boundary conditions, regularity, constants,
  domains, estimates, and weak/strong formulation choices.
- Combinatorics and graph theory: state finite/infinite setting, graph
  conventions, extremal parameters, random model, and dependency method.
- Logic, foundations, and category theory: state formal system, semantics,
  universe/size conventions, functorial direction, and coherence assumptions.
- Probability and statistics: state sample spaces, filtrations, distributions,
  estimators, sample sizes, confidence or concentration statements, and
  simulation conditions.
- Optimization: state variables, feasible sets, assumptions, algorithm steps,
  convergence claims, rates, solver/data conditions, and failure modes.
- Numerical analysis and scientific computing: include discretization, error
  metrics, stability conditions, implementation settings, and reproducibility.
- Dynamical systems: record phase space, invariant sets, stability notions,
  bifurcation parameters, and qualitative diagrams.
- Control systems: record state/input/output spaces, controllability or
  observability assumptions, stability notion, controller class, and robustness
  margins.
- Information, coding, and cryptography: record alphabets, channel or adversary
  model, rate/security parameter, asymptotic regime, and theorem status.
- Teaching decks: optimize for one concept per slide, worked examples, recap
  frames, and exercises rather than paper-style claim density.

## Review Rules

- Do not remove assumptions or quantifiers to fit a slide.
- Do not upgrade conjectures, heuristics, experiments, or proof sketches into
  proved statements.
- Do not invent citations, theorem names, lemma dependencies, or numeric
  results.
- Keep formulas readable using `align`, `split`, `multline`, `cases`, and
  short prose anchors; avoid raw `$$`.
- Use overlays only when they help the argument. Overlays must not change
  equation numbering or hide assumptions.
- Prefer relative paths for figures and data. Do not reference local absolute
  paths.
- Treat institutional logos, school colors, and downloaded templates as
  license-gated assets.

## Failure Modes

- Missing source packet: list required sources and provide only a deck outline.
- Conflicting sources: identify the conflict and ask which source is
  authoritative.
- Compile failure: report root file, command, engine, first fatal error,
  missing files, unresolved references/citations, and the smallest next fix.
- Layout failure: identify overloaded frames, long formulas, overfull boxes,
  unreadable figures, and title/navigation collisions.
- Template mismatch: restore the selected layout and explicit style changes,
  recompile, and compare again. Do not present matching colors as compliance.
- License or branding uncertainty: keep the template in the reference index and
  do not vendor it into public templates.

## References

Read only the relevant files:

- `references/math-domain-patterns.md`
- `references/build-and-layout-audit.md`
- `references/template-source-index.md`
- `references/template-policy.md`
- `templates/preview-gallery.md`
- `templates/previews/`
- `templates/catalog.yaml`

``````

### [skills/paper-writing/SKILL.md](https://github.com/VeryMath/AI4Math-Writing/blob/f92a6a12b1e012b5406f72e3190af80089a8c3d1/skills/paper-writing/SKILL.md)

``````markdown
---
name: paper-writing
description: Use when drafting, revising, or auditing source-grounded mathematical paper text, including abstracts, introductions, related work, theorem exposition, experiment narratives, revision plans, and response letters.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Paper Writing

Use this skill to help write mathematical papers from verified sources, notes,
proof artifacts, experiment logs, or reviewer feedback. The workflow is for
paper writing; unsupported-claim control is a required review step, not a
separate public skill.

## Use When

Use this skill when the user wants to:

- draft or revise a mathematical paper section;
- turn proof notes, experiment logs, or reading notes into paper text;
- prepare related work, positioning, abstracts, introductions, or conclusions;
- respond to reviewer comments with evidence-backed changes;
- audit a draft for unsupported claims, missing citations, unclear assumptions,
  or overstated contributions.

Do not use this skill to invent theorems, experiments, citations, author claims,
or results that are not supported by the provided evidence.

## Inputs

- Required: writing goal, target section or deliverable, and source materials.
- Optional: target venue, audience, style constraints, citation policy, reviewer
  comments, theorem/proof files, experiment logs, figures, or bibliography.

If source materials are missing, stop and ask for them or produce only an
explicit outline of needed evidence. For recurring work, start from
`templates/source-packet.md`.

## Outputs

- Draft or revised paper text.
- Claim-evidence notes for substantive mathematical, empirical, or literature
  claims.
- A list of unsupported, uncertain, or citation-needed statements.
- Suggested next edits and required source checks.

## Subskill Routing

Read `skills/registry.yaml` when the task needs a specialized audit.

| Need | Subskill |
| --- | --- |
| Build a rapid paper skeleton, section plan, or result dependency map before prose | `paper-skeleton-and-logical-architecture` |
| Map claims to proofs, citations, experiments, or uncertainty | `claim-evidence-ledger` |
| Audit theorem assumptions, proof obligations, edge cases, or external theorem fit | `proof-obligation-and-assumption-audit` |
| Check notation drift, variable reuse, symbol scope, domains, or dimensions | `notation-and-variable-consistency` |
| Improve displayed formulas, derivations, theorem/proof environments, and formula prose | `formula-environment-and-readability` |
| Check LaTeX builds, labels, references, citations, macros, floats, layout warnings, and submission preflight risks | `latex-build-and-layout-audit` |

## Bundled Templates

- `templates/source-packet.md`: collect the evidence packet before writing.
- `templates/rapid-prototype-paper-skeleton.md`: plan the paper structure,
  contribution spine, and result dependency map.
- `templates/claim-evidence-ledger.md`: trace claims to proof, citation,
  experiment, or explicit uncertainty.
- `templates/proof-obligation-ledger.md`: audit assumptions, dependencies,
  external result fit, and uncovered cases.
- `templates/submission-readiness.md`: check build, source package, arXiv, and
  venue readiness.

## Workflow

1. Identify the writing task: paper skeleton, section draft, revision, related
   work, theorem exposition, experiment narrative, or response letter.
2. Inventory the source packet: notes, papers, proofs, code logs, data, figures,
   bibliography, and reviewer comments.
3. For early-stage papers, build a rapid skeleton before drafting: contribution
   spine, section map, result dependency map, and explicit gaps.
4. Extract only supported claims, definitions, assumptions, results, limitations,
   and citation anchors.
5. Load a subskill when the task needs a skeleton, proof-obligation audit,
   focused ledger, notation check, formula rewrite, or LaTeX audit.
6. Draft or revise the target text in the requested style.
7. Run a support audit: mark every important claim as supported, needs citation,
   needs proof, needs experiment, or should be softened/removed.
8. Return the text plus review notes, not just polished prose.

## Review Rules

- Preserve mathematical conditions and quantifiers.
- Distinguish theorem, conjecture, experiment, intuition, and future work.
- Treat "has a citation or proof sketch" as weaker than "all assumptions and
  proof obligations are covered".
- Do not fabricate citations, venues, author positions, numeric results, or
  proof status.
- Mark uncertain statements explicitly instead of filling gaps.
- Keep AI contribution wording factual and modest when writing acknowledgments,
  limitations, or methodology sections.

## Failure Modes

- Missing source packet: produce an evidence request, not a full draft.
- Conflicting sources: show the conflict and ask which source is authoritative.
- Unverified proof or experiment: write provisional language and list the
  verification still needed.
- Citation gap: mark `citation needed` with the claim it supports.

``````

### [skills/paper-writing/skills/claim-evidence-ledger/SKILL.md](https://github.com/VeryMath/AI4Math-Writing/blob/f92a6a12b1e012b5406f72e3190af80089a8c3d1/skills/paper-writing/skills/claim-evidence-ledger/SKILL.md)

``````markdown
---
name: claim-evidence-ledger
description: Use when auditing mathematical paper drafts for supported claims, missing citations, overclaims, proof status, experiment support, or source-to-text traceability.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Claim Evidence Ledger

Build a claim ledger before polishing prose. The goal is to make every
substantive statement traceable to a proof, experiment, citation, or explicit
uncertainty.

## Inputs

- Paper draft or target section.
- Source packet: theorem statements, proof notes, experiment logs, figures,
  bibliography, related-work notes, reviewer comments, or prior drafts.
- Optional venue/audience constraints and citation policy.

If sources are missing, request the source packet or produce only an evidence
request.

## Output Contract

Return a table with:

| Field | Meaning |
| --- | --- |
| `claim` | The exact or paraphrased paper claim |
| `location` | Section, paragraph, theorem, figure, or equation |
| `type` | `theorem`, `proof`, `experiment`, `citation`, `positioning`, `limitation`, `future-work` |
| `support` | Source file, theorem, log, citation key, or reviewer comment |
| `status` | `supported`, `citation-needed`, `needs-proof`, `needs-experiment`, `overclaimed`, `unsupported`, `uncertain` |
| `action` | Keep, cite, soften, remove, verify, or ask human |

## Workflow

1. Extract claims from the target text.
2. Classify each claim by mathematical, empirical, literature, or contribution
   role.
3. Match claims to source evidence.
4. For mathematical claims, distinguish "has a proof sketch" from "assumptions,
   dependencies, and proof obligations have been audited"; route the latter to
   `proof-obligation-and-assumption-audit` when needed.
5. Mark unsupported claims instead of rewriting them as if they were true.
6. Suggest edits that preserve the strongest source-backed version.

## Review Rules

- Do not invent citation keys, theorem numbers, experiments, or author claims.
- Keep theorem/proof status distinct from conjecture, heuristic, or empirical
  evidence.
- Do not mark a theorem claim fully supported when assumptions, dependency fit,
  or edge cases are still unaudited.
- Treat abstract, introduction, and conclusion claims as high risk because they
  compress and often overstate results.

``````

### [skills/paper-writing/skills/formula-environment-and-readability/SKILL.md](https://github.com/VeryMath/AI4Math-Writing/blob/f92a6a12b1e012b5406f72e3190af80089a8c3d1/skills/paper-writing/skills/formula-environment-and-readability/SKILL.md)

``````markdown
---
name: formula-environment-and-readability
description: Use when improving mathematical formulas, displayed derivations, theorem/proof environments, equation alignment, cases blocks, long displays, or formula-to-prose readability in paper drafts.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Formula Environment And Readability

Improve displayed mathematics so formulas communicate the argument. Environment
choice is part of exposition: it should reveal structure without changing
meaning.

## Inputs

- TeX or draft text containing formulas, theorem statements, proofs, algorithms,
  or derivations.
- Optional venue class constraints and style preferences.

## Output Contract

Return:

- Formula findings: location, issue, proposed environment or rewrite, and
  meaning-risk level.
- Revised snippets for high-value displays.
- Notes where a formula requires a correctness or notation audit before rewrite.

## Workflow

1. Identify long, dense, or ambiguous displayed formulas.
2. Check whether the surrounding prose states what the formula does.
3. Choose environments by role: `equation` for a single object, `align` for
   aligned derivations, `split` for one numbered multi-line equation,
   `multline` for long expressions, and `cases` for piecewise definitions.
4. Remove brittle manual spacing and avoid `eqnarray` and raw `$$`.
5. Preserve labels, numbering intent, punctuation, and mathematical meaning.

## Review Rules

- Do not make formulas shorter by deleting assumptions, quantifiers, or terms.
- Flag a displayed formula when the prose and formula disagree.
- Prefer readability over clever compression in proof-critical derivations.

``````

### [skills/paper-writing/skills/latex-build-and-layout-audit/SKILL.md](https://github.com/VeryMath/AI4Math-Writing/blob/f92a6a12b1e012b5406f72e3190af80089a8c3d1/skills/paper-writing/skills/latex-build-and-layout-audit/SKILL.md)

``````markdown
---
name: latex-build-and-layout-audit
description: Use when checking LaTeX paper projects for compilation, latexmk logs, undefined references, citation issues, duplicate labels, macro/package hygiene, layout warnings, floats, arXiv, or venue compatibility.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# LaTeX Build And Layout Audit

Audit whether a mathematical paper can be built and submitted reliably. This
skill handles mechanical LaTeX quality, not proof correctness.

## Inputs

- Full TeX source tree, bibliography, figures, class/style files, and target
  venue or arXiv constraints.
- Optional existing PDF, `.log`, `.blg`, `.bbl`, or build command.

## Output Contract

Return:

- Build status and exact command used or recommended.
- Hard failures: fatal compile errors, undefined references/citations, duplicate
  labels, missing files, broken bibliography, or incompatible packages.
- Soft warnings: overfull/underfull boxes, float congestion, page-limit risks,
  fragile macros, and arXiv compatibility concerns.
- Submission preflight: source package portability, clean build reproducibility,
  TeX Live compatibility, required generated files, and submission manifest
  gaps.
- Patch suggestions with file path, location, rationale, and meaning-risk label.

## Workflow

1. Inspect project structure and identify the root `.tex` file.
2. Prefer `latexmk -pdf -interaction=nonstopmode -halt-on-error <root>.tex`
   when running a build is allowed.
3. Read logs for errors, warnings, references, citations, labels, and box issues.
4. Check source package portability before upload: absolute paths, local-only
   paths, spaces or fragile file names, missing style files, missing class files,
   missing bibliography files, missing figures, and case-sensitive path issues.
5. Check arXiv and venue preflight risks: TeX Live version assumptions,
   unsupported external commands, shell escape requirements, stale `.bbl`,
   figure format/engine mismatches, `\include` paths that write aux files below
   the top directory, and policy-forbidden watermarks, referee notes, or margin
   comments.
6. Produce or request a submission manifest listing root file, build command,
   engine, bibliography mode, custom `.sty/.cls/.bst` files, figures,
   supplements, code/data links, and unresolved risks.
7. Separate mechanical fixes from edits that could affect mathematical meaning.

## Preflight Checklist

- Clean build: remove generated artifacts or build in a fresh directory, run the
  stated command, and report remaining fatal errors, rerun warnings, undefined
  references/citations, duplicate labels, and `.blg` errors.
- Path hygiene: flag absolute paths, local machine paths, mixed-case includes,
  spaces in source package file names, and references to files outside the
  submission tree.
- Dependency hygiene: flag missing style/class/bibliography/figure files and
  custom macros that only exist in a local TeX installation.
- arXiv readiness: note TeX Live compatibility, `.bbl` consistency, figure
  format/engine fit, noninteractive build requirements, and source package
  completeness.
- Venue readiness: compare against the provided venue profile or checklist
  instead of guessing hidden venue requirements.

## Review Rules

- Ask before running long builds, installing TeX packages, or changing class
  files.
- Do not silence warnings by hiding content or changing math meaning.
- Treat build reproducibility as part of the paper deliverable.
- Do not turn this audit into proof review; route mathematical support issues
  to `proof-obligation-and-assumption-audit` or `claim-evidence-ledger`.

``````

### [skills/paper-writing/skills/notation-and-variable-consistency/SKILL.md](https://github.com/VeryMath/AI4Math-Writing/blob/f92a6a12b1e012b5406f72e3190af80089a8c3d1/skills/paper-writing/skills/notation-and-variable-consistency/SKILL.md)

``````markdown
---
name: notation-and-variable-consistency
description: Use when checking mathematical paper drafts for notation drift, variable reuse, undefined symbols, inconsistent domains, index conventions, or scalar/vector/matrix ambiguity.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Notation And Variable Consistency

Maintain a symbol ledger so notation supports comprehension and does not hide
mathematical errors.

## Inputs

- Full draft or selected sections in TeX, Markdown, or plain text.
- Definitions, theorem statements, proof notes, and formula-heavy sections.
- Optional notation conventions from the target venue or research group.

## Output Contract

Return:

- Symbol ledger: symbol, first definition, type/domain, scope, dimensions, and
  where it is reused.
- Drift report: overloaded symbols, undefined symbols, renamed objects, index
  changes, and conflicting conventions.
- Patch suggestions: concrete text or TeX edits with meaning-preservation notes.

## Workflow

1. Scan definitions, theorem statements, algorithms, equations, proofs, and
   figures for symbols.
2. Record first-use locations and expected mathematical roles.
3. Compare later uses against the ledger.
4. Flag domain, dimension, index, and notation conflicts.
5. Propose minimal renaming or clarification edits.

## Review Rules

- Do not rename symbols globally without checking proof dependencies.
- Treat variable alignment as semantic, not cosmetic, when it affects indexing,
  dimensions, or object identity.
- Preserve common field conventions such as `n`, `d`, `x`, `X`, `A`, `\epsilon`,
  and `\delta` unless the draft uses them inconsistently.

``````

### [skills/paper-writing/skills/paper-skeleton-and-logical-architecture/SKILL.md](https://github.com/VeryMath/AI4Math-Writing/blob/f92a6a12b1e012b5406f72e3190af80089a8c3d1/skills/paper-writing/skills/paper-skeleton-and-logical-architecture/SKILL.md)

``````markdown
---
name: paper-skeleton-and-logical-architecture
description: Use when turning mathematical notes, theorem statements, proof sketches, experiments, or reading outputs into a paper skeleton, section plan, result dependency map, or contribution architecture before prose drafting.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Paper Skeleton And Logical Architecture

Build the paper's mathematical architecture before polishing prose. The goal is
to make definitions, results, dependencies, proof placeholders, examples, and
section roles visible early enough to catch gaps.

## Inputs

- Source packet: definitions, theorem statements, lemmas, proof sketches,
  experiment logs, figures, reading notes, and intended target venue.
- Optional existing outline, draft, reviewer comments, or page constraints.

If the source packet is missing, request it or produce only a checklist of
materials needed for a skeleton.

## Output Contract

Return:

- Paper skeleton: section order, purpose of each section, and expected inputs.
- Result dependency map: definitions, assumptions, lemmas, propositions,
  theorems, corollaries, algorithms, experiments, and figures.
- Gap list: missing definitions, missing proof sketches, unsupported examples,
  unplaced results, circular dependencies, and intro/abstract claims that do not
  match the technical core.
- Drafting plan: what can be written now, what needs proof/citation/experiment
  evidence first, and which subskill should run next.

## Workflow

1. Inventory source materials before writing.
2. Identify the main result, supporting results, and reader prerequisites.
3. Build a dependency map from definitions to claims and from claims to proof or
   empirical support.
4. Assign each section a job: motivation, background, setup, main result, proof,
   examples, experiments, limitations, or conclusion.
5. Mark placeholders explicitly; do not fill missing proofs, citations, or
   experiments with plausible prose.
6. Route theorem-risk items to `proof-obligation-and-assumption-audit` and
   support-risk items to `claim-evidence-ledger`.

## Review Rules

- Prefer a sparse skeleton over fluent prose when dependencies are unclear.
- Keep introduction, abstract, and conclusion claims weaker than or equal to the
  verified technical results.
- Do not add new mathematical claims to make the story smoother.
- Treat examples and experiments as structural evidence only after their source
  logs or statements are present.

``````

### [skills/paper-writing/skills/proof-obligation-and-assumption-audit/SKILL.md](https://github.com/VeryMath/AI4Math-Writing/blob/f92a6a12b1e012b5406f72e3190af80089a8c3d1/skills/paper-writing/skills/proof-obligation-and-assumption-audit/SKILL.md)

``````markdown
---
name: proof-obligation-and-assumption-audit
description: Use when checking mathematical paper results for assumptions, quantifiers, domains, dependency fit, edge cases, external theorem use, proof coverage, or theorem-to-claim consistency.
---


## Skill Version Check

Before using this Skill for a research task, resolve this SKILL.md to its actual source file (follow installation symlinks). The shared checker is `../../../../scripts/check_skill_version.py` relative to this file's directory. Run it with Python 3.10+ and Git; use one absolute task-record directory outside the installed repository for the entire research task:

    python "<absolute checker path>" --skill "<absolute SKILL.md path>" --task-dir "<absolute task record directory>"

If `pinned=true`, use that version and keep it unchanged; repeat this check when reloading the Skill. For `update_available`, `different_version`, `local_ahead`, `stale`, or `locally_modified`, briefly show the upstream status and available change summary, then ask whether to keep the current version or update. Never overwrite local modifications or automatically update. After the user chooses the version, rerun with `--pin` and the same task directory. An approved update must be checked again from the updated checkout before pinning. For `unknown`, report the reason; if a local Git snapshot is available and the user chooses to proceed, pin it without claiming it is current. If the checker or Git checkout is unavailable, report that version verification is unavailable. On `task_version_changed`, stop using the changed Skill for the current task. Never delete or replace an existing task record to bypass this check.

# Proof Obligation And Assumption Audit

Audit whether a mathematical result is supported by its stated assumptions,
dependencies, and proof coverage. This is a writing review, not automated
theorem proving: it identifies obligations and risks that paper prose must not
hide.

## Inputs

- Theorem, proposition, lemma, corollary, algorithm guarantee, or experiment
  claim under review.
- Proof sketch or proof text, definitions, notation ledger, cited external
  results, and relevant source notes.
- Optional venue standards or reviewer comments.

If proof material is unavailable, mark the result provisional instead of
rewriting it as proved.

## Output Contract

Return a proof-obligation table with:

| Field | Meaning |
| --- | --- |
| `result` | The theorem, lemma, proposition, or claim under review |
| `assumptions` | Quantifiers, domains, regularity, constraints, and boundary conditions |
| `dependencies` | Definitions, previous results, external theorems, experiments, or algorithms used |
| `obligation` | What the proof must establish or verify |
| `coverage` | `covered`, `partial`, `missing`, `conflicting`, or `unclear` |
| `risk` | Meaning-preserving issue, missing case, overclaim, citation-fit risk, or notation risk |
| `action` | Keep, soften, split, add assumption, cite precisely, prove, verify, or ask human |

## Workflow

1. Restate the result with all quantifiers, domains, and assumptions visible.
2. List proof obligations: existence, uniqueness, invariance, convergence,
   optimality, bounds, limiting cases, case splits, and dependency conditions.
3. Check every cited external theorem against its original assumptions and
   conclusion strength when sources are available.
4. Compare proof coverage to obligations; mark missing or partial cases without
   patching the mathematics.
5. Suggest wording changes only when they preserve the verified mathematical
   meaning.

## Review Rules

- Do not strengthen a theorem to match the desired contribution.
- Do not weaken or drop assumptions without checking proof dependencies.
- Keep empirical evidence, heuristic arguments, conjectures, and formal proof
  status separate.
- Route notation conflicts to `notation-and-variable-consistency` before making
  semantic judgments that depend on symbols or dimensions.

``````