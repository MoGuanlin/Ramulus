<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/banner-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/banner-light.svg">
    <img src="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/banner-light.svg" width="100%" alt="枝索 Ramulux：面向持续研究的多智能体系统，从最初的想法到闭合">
  </picture>
</p>

<p align="center"><a href="https://github.com/MoGuanlin/ramulux">English</a> | <b>简体中文</b></p>

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/motto-zh-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/motto-zh-light.svg">
    <img src="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/motto-zh-light.svg" width="440" alt="因枝以振叶，观澜而索源。">
  </picture>
</p>

<p align="center">
  <a href="https://arxiv.org/abs/2612.41435"><img alt="arXiv:2612.41435" src="https://img.shields.io/badge/arXiv-2612.41435-b31b1b.svg"></a>
  <a href="https://github.com/MoGuanlin/ramulux/actions/workflows/ci.yml"><img alt="CI 状态" src="https://github.com/MoGuanlin/ramulux/actions/workflows/ci.yml/badge.svg"></a>
  <a href="https://github.com/MoGuanlin/ramulux/releases/latest"><img alt="最新发布" src="https://img.shields.io/github/v/release/MoGuanlin/ramulux?label=release"></a>
  <a href="LICENSE"><img alt="许可：Apache 2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue.svg"></a>
</p>

<p align="center">
  <b>枝索 Ramulux</b> 是一个面向长程科研的多智能体系统：从自主提出问题到在研究树上持续攻坚，直至产出经严格核验的闭合结论。
</p>

<p align="center">
  <a href="#核心突破">核心突破</a> &nbsp;|&nbsp;
  <a href="#工作原理">工作原理</a> &nbsp;|&nbsp;
  <a href="#快速开始">快速开始</a> &nbsp;|&nbsp;
  <a href="#文档索引">文档索引</a> &nbsp;|&nbsp;
  <a href="#引用与许可">引用与许可</a>
</p>

<table align="center">
  <tr>
    <th align="left">证明归档</th>
    <td><a href="https://github.com/MoGuanlin/ramulux/releases/download/v1.2/delaunay-stretch-factor.zip">Delaunay 精确伸展因子两套证明、Lean 4 形式化与验证脚本</a>，ZIP 4.0&nbsp;MB</td>
  </tr>
  <tr>
    <th align="left">系统源码</th>
    <td><a href="https://github.com/MoGuanlin/ramulux/releases/download/v1.2/ramulux-1.2.0.zip">枝索 v1.2 完整源码</a>，ZIP 0.9&nbsp;MB；论文见 <a href="https://arxiv.org/abs/2612.41435">arXiv:2612.41435</a></td>
  </tr>
</table>

---

## 核心突破

平面 Delaunay 三角剖分的最坏情况伸展因子悬而未决近四十年，此前已知最优上下界为 `1.5949` 与 `1.5932`。枝索独立完成了**两套完整证明**，确定其精确值为 **1.5934986…**[^1]，两套证明的主定理均已通过 **Lean 4 形式化**与区间及精确算术脚本机检。

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/bounds-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/bounds-light.svg">
    <img src="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/bounds-light.svg" width="94%" alt="1987 年至本工作平面 Delaunay 三角剖分最坏情况伸展因子的历次上下界与精确值 1.5934986...">
  </picture>
</p>

| 证明路线 | 特点 | 文档与机检 |
|---|---|---|
| **圆盘链法** | 延续经典圆盘链框架，并证明一般位置整点有限集同样可逼近精确值 | [`proof_chains.pdf`](delaunay-stretch-factor/chains/proof_chains.pdf) 56 页，[Lean 4 与区间验证程序](delaunay-stretch-factor/chains/README.md) |
| **直接法** | 不依赖圆盘链，直接在平面三角剖分上完成上下界闭合 | [`proof_direct.pdf`](delaunay-stretch-factor/direct/proof_direct.pdf) 50 页，[Lean 4 与区间验证程序](delaunay-stretch-factor/direct/README.md) |

**与直接调用同一大模型对比：** 论文里做过对照：把两道题直接交给同一个大模型，一种是用 ChatGPT 网页端，一种是用单智能体。四次作答都给出了下界的证明，没有一次证出与之匹配的上界。

| 所证上界 | 圆盘链路线问题 | 直接法问题 |
|---|---|---|
| GPT-6.3 Astra Pro 网页端 | 略低于 1.5949 | 1.75 |
| GPT-6.3 Astra 单智能体 | 略低于 1.5949 | 1.8 |
| **枝索 Ramulux** | **1.5934986…** | **1.5934986…** |

除攻坚既定难题外，枝索还可从一段领域描述出发自主发现并筛选高价值研究问题，完整实验与衍生工作见[论文](https://arxiv.org/abs/2612.41435)第 4 节及示例主题包 [`topics/dt-llm/`](topics/dt-llm/)。

## 工作原理

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/system-zh-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/system-zh-light.svg">
    <img src="https://cdn.jsdelivr.net/gh/MoGuanlin/ramulux@44b5f6a/assets/system-zh-light.svg" width="100%" alt="枝索双层架构与节点内部结构：外层出题循环在初步尝试阶段调用内层短程探索；内层由全新智能体向不含大模型的确定性引擎提交报告，维护显式研究树；每个节点包含命题契约、证明与外部引文、独立核验与修复抢救以及只读锁定状态。">
  </picture>
</p>

**显式研究树与节点契约，让推理突破上下文上限。** 所有论断、证明、冻结引文与检查结论都沉淀为结构化节点，通过核验后永久锁定为只读。每次任务由全新智能体从树状态重新出发，跨上百步任务仍能精确复用前序引理，不会因会话拉长而遗忘或自相矛盾。

**在长程探索中同时守住创新性与一致性。** 问题定义、基准文献与闭合标准在启动即锁定，任何智能体都无权篡改目标或因受挫轻易放弃；与此同时，系统并行开辟多条路线、要求兄弟分支具备结构性差异，并每推进三步强制复盘全局，在严守原问题的前提下持续激发新思路、及时回溯止损。

**以实证试探与系统硬约束取代脆弱的提示词自律。** 外层出题不靠纸面空评，而是在初步尝试阶段直接调用内层引擎真刀真枪试探，凭真实探索记录交由独立评委裁决；内层由不含大模型的确定性引擎独占写入权限，通过事务预演、内容账本与证伪优先核查，把学术严谨性落成不可绕过的系统边界。

论文术语与代码实现的完整映射见 [docs/code-map.md](docs/code-map.md)。

## 快速开始

### 验证 Delaunay 证明

只需 Python 3.11 及以上版本与 `g++`（C++17），无需 API 密钥，四核机器约六分钟即可跑完全部数值验证脚本。

```bash
git clone https://github.com/MoGuanlin/ramulux.git
cd ramulux
python3 -m venv .venv && source .venv/bin/activate
python3 -m pip install -r delaunay-stretch-factor/requirements.txt
bash delaunay-stretch-factor/verify_all.sh
```

两套 Lean 4 项目的编译命令与分节对照见 [delaunay-stretch-factor/README.md](delaunay-stretch-factor/README.md)。

### 运行枝索系统

支持 Linux 与 macOS，需 Python 3.10 及以上版本与 [Codex CLI](https://github.com/openai/codex) 0.177.1 及以上版本，枝索自身仅依赖 Python 标准库。

```bash
cp config/secrets.env.example config/secrets.env
chmod 600 config/secrets.env
./qloop.sh doctor --live

./qloop.sh plan --loops 1
./qloop.sh run --name demo --loops 1 --explore-with explorer --max-usd 60
./qloop.sh expand --name demo --qid Q001
./qloop.sh expand --name demo --qid Q001 --approve --by alice --max-usd 200
```

> [!IMPORTANT]
> 智能体会执行 shell 命令并下载文件，且默认不设费用上限。请使用设有硬性消费上限的 `CODEX_API_KEY`，每次运行显式指定 `--max-usd`，并在容器或虚拟机中执行长程探索，详见 [SECURITY.md](SECURITY.md)。低成本试跑配置、自定义主题包与独立引擎命令见 [docs/question-loop.md](docs/question-loop.md) 与 [engine/ramulus/docs/USAGE.md](engine/ramulus/docs/USAGE.md)。

## 文档索引

| 目录或文档 | 说明 |
|---|---|
| [`engine/ramulus/`](engine/ramulus/README.md) | 研究树核心引擎，见[使用指南](engine/ramulus/docs/USAGE.md)、[系统架构](engine/ramulus/docs/ARCHITECTURE.md)与[问题包说明](engine/ramulus/problems/README.md) |
| [`qloop/`](qloop/) 与 [`topics/`](topics/README.md) | 出题循环与主题包，见[出题指南](docs/question-loop.md)与[配置说明](docs/configuration.md) |
| [`delaunay-stretch-factor/`](delaunay-stretch-factor/README.md) | 两套完整证明 PDF、Lean 4 工程、数值验证脚本与初始问题包 |
| [`docs/code-map.md`](docs/code-map.md) | 论文术语、代码命名与完整目录对照 |

## 引用与许可

如果本研究、证明或验证程序对你的工作有帮助，请引用中国科学技术大学 Guanlin Mo、Kangke Cheng 与 Hu Ding 的论文：

```bibtex
@misc{mo2026ramulus,
  title         = {Ramulus: A Multi-Agent System for Sustained Research,
                   from First Idea to Closure},
  author        = {Guanlin Mo and Kangke Cheng and Hu Ding},
  year          = {2026},
  eprint        = {2612.41435},
  archivePrefix = {arXiv},
  primaryClass  = {cs.AI},
  url           = {https://arxiv.org/abs/2612.41435}
}
```

欢迎通过 [CONTRIBUTING.md](CONTRIBUTING.md) 提交问题反馈与新主题包，安全漏洞请遵循 [SECURITY.md](SECURITY.md) 私密报告。本项目采用 [Apache License 2.0](LICENSE) 开源发布；论文与引擎命令行沿用曾用名 *Ramulus*[^2]。

[^1]: 本项研究进行期间，我们获悉 Yutong Ai 独立发布了[同一数值的证明](https://doi.org/10.5281/zenodo.25481249)，该证明与本文两套证明的关系详见论文 Remark 1。
[^2]: 出于对智能体领域已有同名项目的尊重，本系统由原名 Ramulus 更名为 Ramulux。
