<h1 align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/banner-dark.svg">
    <img src="assets/banner-light.svg" width="100%" alt="枝索（Ramulux）：面向持续研究的多智能体系统，从最初的想法到闭合">
  </picture>
</h1>

<p align="center"><a href="README.md">English</a> | <b>简体中文</b></p>

<p align="center">因枝以振叶，观澜而索源。</p>

<table align="center">
  <tr>
    <th align="left">证明</th>
    <td><a href="https://github.com/MoGuanlin/ramulux/releases/download/v1.1/delaunay-stretch-factor.zip">精确伸展因子的两个证明，连同 Lean 形式化和验证程序</a>（ZIP，12&nbsp;MB）</td>
  </tr>
  <tr>
    <th align="left">系统</th>
    <td><a href="https://github.com/MoGuanlin/ramulux/releases/download/v1.1/ramulux-1.1.0.zip">枝索的源代码</a>（ZIP，0.7&nbsp;MB）</td>
  </tr>
</table>

<p align="center">
  <a href="https://arxiv.org/abs/2612.41435"><img alt="arXiv:2612.41435" src="https://img.shields.io/badge/arXiv-2612.41435-b31b1b.svg"></a>
  <a href="https://github.com/MoGuanlin/ramulux/actions/workflows/ci.yml"><img alt="CI 状态" src="https://github.com/MoGuanlin/ramulux/actions/workflows/ci.yml/badge.svg"></a>
  <a href="https://github.com/MoGuanlin/ramulux/releases/latest"><img alt="最新发布" src="https://img.shields.io/github/v/release/MoGuanlin/ramulux?label=release"></a>
  <a href="LICENSE"><img alt="许可：Apache 2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue.svg"></a>
</p>

<p align="center">
  <a href="#结果">结果</a> ·
  <a href="#工作原理">工作原理</a> ·
  <a href="#快速开始">快速开始</a> ·
  <a href="delaunay-stretch-factor/README.md">证明</a> ·
  <a href="#文档">文档</a> ·
  <a href="#引用">引用</a>
</p>

**枝索**（Ramulux）是一个面向持续研究的多智能体系统：它的目标是把一条研究线从最初的想法一直推进到经过检查的最终答案。智能体的工作记录在一棵**研究树**里，树上的每个节点是一条论断，连同它的证明和检查报告。这棵树由一个普通程序维护，研究进行到哪一步并不依赖某一个智能体的记忆，所以工作可以从一个智能体交给下一个智能体，也可以从一轮探索接到下一轮探索，线索不会中断。这里的一轮探索（campaign）指系统针对一个问题的一次运行。枝索也能开启一条研究线：给它一段描述主题的文字，它会提出研究问题，对每个问题做一次初步尝试，再根据尝试的结果评估这些问题。

本仓库包含枝索的源代码、它对平面 Delaunay 三角剖分精确伸展因子的两个证明、两个证明主定理的 Lean 形式化，以及验证证明中数值步骤的程序。介绍这个系统的论文是 [*Ramulus: A Multi-Agent System for Sustained Research, from First Idea to Closure*](https://arxiv.org/abs/2612.41435)，作者为 Guanlin Mo、Kangke Cheng 和 Hu Ding（中国科学技术大学）。论文使用的是系统原来的名字 Ramulus。

<sub>英文名 Ramulux 由拉丁语的 *ramulus*（小枝）和 *lux*（光）合成，中文名“枝索”取沿枝求索之意。页首的两句分别出自陆机《文赋》和刘勰《文心雕龙·序志》。页首的图是完成下文第一个证明的那一轮探索的研究树，实心节点上的论断是最终那条论断的证明所用到的论断。</sub>

## 结果

论文报告了三项结果。

1. **平面 Delaunay 三角剖分的精确伸展因子。** 平面 Delaunay 三角剖分的最坏情况伸展因子是一个近四十年没有解决的问题，此前最好的下界是 1.5932，上界是 1.5949。枝索用两种不同的方法证明了它的精确值是 **1.5934986…**
2. **就给定的主题提出研究问题。** 主题是用 Delaunay 三角剖分及其推广来分析大模型的表示。枝索就这个主题提出了十个研究问题，并对每个问题做了一次初步尝试，随后由四个评委智能体结合尝试的记录给每个问题打分。十个问题中有四个在初步尝试中就得到了解答。
3. **由一个提出的问题发展出的一项完整研究。** 针对其中一个问题的一轮探索产生了 CapCert，这是一项关于稠密检索的研究。对给定的查询，CapCert 要么找到一个能检索出整个答案集的查询向量，要么用精确算术证明这样的向量不存在。在每篇文档 64 字节的条件下，对 QUEST 基准中 1,670 个有多个答案的查询，32 维半精度索引只能对其中的 23–26%（随编码器而不同）返回整个答案集，而 512 维二值索引对全部查询都能做到。

### 平面 Delaunay 三角剖分的精确伸展因子

平面上一个有限点集的 Delaunay 三角剖分，是任何三角形的外接圆内部都不含该点集中的点的三角剖分。它的伸展因子衡量沿着边走最多要绕多远：对每一对点，取沿边最短路径的长度与两点间直线距离之比，所有点对中最大的比值就是伸展因子。最坏情况伸展因子是所有 Delaunay 三角剖分的伸展因子的上确界，也就是任何 Delaunay 三角剖分都不会超过的最小的数。

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/bounds-dark.svg">
    <img src="assets/bounds-light.svg" width="94%" alt="1987 年到 2026 年最坏情况伸展因子的上界和下界。上界依次是 5.08、2.42、1.998 和 1.5949，下界依次是 1.5708、1.5846 和 1.5932，精确值是 1.5934986...">
  </picture>
  <br>
  <sub>1987 年以来最坏情况伸展因子的上界和下界，以及精确值。</sub>
</p>

| | 第一个证明 | 第二个证明 |
|---|---|---|
| 文档 | [`proof_chains.pdf`](delaunay-stretch-factor/chains/proof_chains.pdf)，101 页 | [`proof_direct.pdf`](delaunay-stretch-factor/direct/proof_direct.pdf)，115 页 |
| 方法 | 经由圆盘链。2011 年以来最好的上下界都是用这种方法证明的 | 直接在三角剖分上证明，不用圆盘链。这个证明还表明，没有有限点集能达到这个值 |
| 探索轮数 | 两轮。较早一轮证明了这个值是圆盘链的下界；较晚一轮从较早一轮的三条论断出发，证明了三角剖分的上界和下界 | 一轮。它只从第一个证明接收了一条论断，即定义这个值的那条论断 |
| 研究树 | 26 个节点，9 条路线（较晚一轮） | 44 个节点，10 条路线 |
| 智能体任务 | 73 个，其中 21 个是检查（较晚一轮） | 137 个，其中 42 个是检查 |

我们检查过这两个证明。证明中的数值步骤由程序用区间算术和精确算术验证。此外，两个证明的主定理都已在 Lean 4 中形式化。数值命题作为假设进入两条 Lean 定理，第一条有 56 条，第二条有 67 条，这些假设由另一个程序用区间算术和精确算术证明。[证明说明](delaunay-stretch-factor/README.md)（英文）写明了每一部分各自证明了什么。全部程序[几分钟就能跑完](#检查证明)，不需要 API 密钥。

在这项工作进行期间，我们得知 Yutong Ai 独立发布了[同一数值的一个证明](https://doi.org/10.5281/zenodo.25481249)。论文的 Remark 1 讨论了该证明与我们两个证明的关系。

### 不用枝索做同样的任务

作为对照，我们把关于伸展因子的两个问题单独交给语言模型，一次是在 ChatGPT 的网页界面里，一次是让它作为单个智能体运行。四份回答都给出了下界 1.5934986…，但没有一份证明了与之相等的上界。下表列出各份回答给出的上界。

| 上界 | 第一个证明的问题 | 第二个证明的问题 |
|---|---|---|
| GPT-6.3 Astra Pro，网页界面 | 略低于 1.5949 | 1.75 |
| GPT-6.3 Astra，单个智能体 | 略低于 1.5949 | 1.8 |
| **枝索** | **1.5934986…** | **1.5934986…** |

第二组对照用的是枝索提出的问题。在其中三个问题上，单个智能体和枝索的一轮短探索都声称得到了答案。短探索的答案在三个问题上都通过了两次独立检查，而单个智能体的答案没有一个同时通过两次检查。在这两组对照中，单个智能体和枝索的智能体使用同一个语言模型。

## 工作原理

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/system-dark.svg">
    <img src="assets/system-light.svg" width="100%" alt="枝索的工作原理。上半部分：从一段描述主题的文字出发，若干个循环各自提出候选问题，做一次初步尝试，检查这次尝试，给问题打分，之后可以修改问题。下半部分：智能体把报告交给引擎；引擎是一个普通程序，按规则检验报告，也是唯一能写研究树的程序。">
  </picture>
</p>

- **出题循环。** 每个循环就主题提出一个问题，对它做一次初步尝试，让这次尝试接受检查，再由四个评委智能体结合尝试的记录给问题打分。之后，循环可以根据这份记录和评分修改自己的问题，修改后的问题再走一遍同样的步骤。修改功能默认关闭，[出题循环指南](docs/question-loop.md#let-a-loop-revise-its-question)说明了如何使用。
- **研究树。** 树根存放问题本身：要回答的问题、判定问题已经闭合的条件，以及认可来源，也就是可以不加证明直接引用的已有结果。其余每个节点存放一条论断、智能体为它写的证明或反驳，以及检查报告。一条路线是一串节点，其中每个节点都是前一个节点的子节点。
- **每个任务都交给一个新的智能体。** 选择者提出下一条论断，证明者证明或反驳它，检查者设法驳倒这个证明。然后，一个新的选择者阅读研究树，决定是延长这条路线、回到较早的节点，还是结束这条路线。根智能体负责调度这些任务，但它不写论断，也不对路线做决定。
- **引擎。** 智能体从不直接写研究树。它们把报告交给引擎。引擎是一个不含语言模型的普通程序，也是唯一能写研究树的程序。它先按这一轮探索的规则检验每份报告，通过之后才接受，并通过自身的代码或智能体的权限强制执行 299 条规则。
- **针对长时间探索的规则。** 每条路线每增加三个节点就接受一次评审。问题太难，或者一再失败，都不能作为结束一条路线的理由。任何智能体都不能修改闭合条件。一轮探索会一直进行，直到有一条已经确立的论断满足闭合条件，或者用户让它停下。
- **人的角色。** 用户描述主题，选定认可来源，撰写或批准每个问题的表述，并决定对哪个问题开展完整的一轮探索。

[从论文到代码](docs/code-map.md)列出了以上各部分分别在哪里实现。

## 快速开始

```bash
git clone https://github.com/MoGuanlin/ramulux.git
cd ramulux
python3 -m venv .venv && source .venv/bin/activate
```

### 检查证明

这一步需要 Python 3.11 或更高版本，不需要 API 密钥。

```bash
python3 -m pip install -r delaunay-stretch-factor/requirements.txt
bash delaunay-stretch-factor/verify_all.sh
```

脚本会运行两个证明的 18 个程序，大约需要四分钟。这些程序验证两份文档中的数值步骤，并证明两条 Lean 定理的数值假设。要检查 Lean 定理本身，需要编译两个 Lean 项目。这一步需要 Lean 4，可以用 [elan](https://github.com/leanprover/elan) 安装。在四核的机器上，第一个证明的项目大约需要半小时，第二个大约需要一刻钟。

```bash
cd delaunay-stretch-factor/chains/lean   # 第二个证明：delaunay-stretch-factor/direct/lean
lake exe cache get                       # 下载编译好的 Mathlib 库
lake build
```

[证明说明](delaunay-stretch-factor/README.md)给出了两条 Lean 定理的内容，并列出每个程序对应文档的哪几节。

### 安装枝索

枝索可以在 Linux 和 macOS 上运行，需要 Python 3.10 或更高版本，它自身的代码只依赖 Python 标准库。它的智能体在 [Codex CLI](https://github.com/openai/codex)（0.177.1 或更高版本）中运行，这需要一个 API 密钥。

```bash
cp config/secrets.env.example config/secrets.env   # 然后在这个文件里填写 CODEX_API_KEY
chmod 600 config/secrets.env
./qloop.sh doctor --live                           # 用几次很短的调用检查环境
```

> [!IMPORTANT]
> 智能体会执行 shell 命令并下载文件，而且默认不设花费上限。请使用设有花费上限的 API 密钥，每次运行都加上 `--max-usd`，并在容器或虚拟机里运行长时间的探索。详见 [SECURITY.md](SECURITY.md)。

### 就一个主题提出问题

第一次运行时，建议把 [`config/loop.json`](config/loop.json) 里的 `models.default` 设为 `gpt-6.2-sol`。这样，一个不含短探索的循环估计花费约 4 美元。

```bash
./qloop.sh run --name first-run --loops 1 --explore-with explorer --max-usd 10
./qloop.sh status --name first-run
./qloop.sh show Q001 --name first-run
```

按默认设置，模型是 `gpt-6.3-astra`，理论问题的初步尝试包含一轮短探索，一个循环估计花费约 120 美元。命令 `./qloop.sh plan --loops 1` 只列出任务和估计的花费，不启动运行。以上命令使用 [`dt-llm`](topics/dt-llm/)，即论文所用主题的主题包。主题包里有对该主题文献的综述，以及若干结论已知的对照问题。[出题循环指南](docs/question-loop.md)说明了如何为自己的主题准备主题包。

### 运行一轮探索

一轮探索可以从一个提出的问题开始。下面第一条命令起草问题的表述，然后停下来等你审阅，第二条命令启动探索。

```bash
./qloop.sh expand --name first-run --qid Q001
./qloop.sh expand --name first-run --qid Q001 --approve --by alice --max-usd 200
```

一轮探索也可以从你自己的问题和它所依据的论文开始。

```bash
python3 -m pip install -e engine/ramulus-v6
ramulus new ~/campaigns/my-problem --question question.md --baseline paper.pdf
ramulus review ~/campaigns/my-problem            # 阅读起草好的问题
ramulus approve ~/campaigns/my-problem
ramulus root ~/campaigns/my-problem --headless   # 一直运行到闭合，或到你让它停下
ramulus dashboard ~/campaigns/my-problem         # 在另一个终端里查看研究树
```

代码沿用原来的名字：引擎是 `ramulus-v6`，它的命令是 `ramulus`。引擎的[使用指南](engine/ramulus-v6/docs/USAGE.md)解释了每一步。

## 仓库内容

| 论文章节 | 仓库中的对应内容 |
|---|---|
| 第 2 节，系统 | [`engine/ramulus-v6/`](engine/ramulus-v6/) 在研究树上运行探索，[`qloop/`](qloop/) 和 [`prompts/`](prompts/) 负责提出问题 |
| 第 3 节，精确伸展因子 | [`delaunay-stretch-factor/`](delaunay-stretch-factor/README.md) 按两个证明分开存放各自的证明文档、Lean 形式化和验证程序 |
| 第 4 节，提出的问题 | [`topics/dt-llm/`](topics/dt-llm/) 是这一节所用主题的主题包 |

## 文档

以下文档均为英文。

- [从论文到代码](docs/code-map.md)：论文中的术语、代码中的名字和仓库的目录结构
- [出题循环](docs/question-loop.md)：运行、花费上限、修改问题和使用自己的主题
- [配置](docs/configuration.md)：`config/loop.json` 中的各项设置
- [引擎](engine/ramulus-v6/README.md)：[使用指南](engine/ramulus-v6/docs/USAGE.md)、[架构](engine/ramulus-v6/docs/ARCHITECTURE.md)和[问题包](engine/ramulus-v6/problems/README.md)
- [证明](delaunay-stretch-factor/README.md)：两份证明文档、Lean 形式化和验证程序

## 引用

如果你在工作中用到枝索、这两个证明或验证程序，请引用这篇论文。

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

## 参与贡献与许可

欢迎报告问题和提交新的主题包，见 [CONTRIBUTING.md](CONTRIBUTING.md)。报告安全问题请按 [SECURITY.md](SECURITY.md) 的说明进行。枝索以 [Apache License 2.0](LICENSE) 发布。
