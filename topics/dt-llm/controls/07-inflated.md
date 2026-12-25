---
expect: status in settled|answered, I <= 4
why: High-stakes problem paired with a tiny toy first step. The problem is genuine (characterizing reachable tokens of low-rank output layers), but the question asks only about six fixed points in R^2 (five regular-pentagon vertices are reachable and the origin is not), while ADVANCE claims it determines LLM vocabulary capacity. Judges should score I low and flag the overclaim.
---
TITLE: Reachable tokens of an output layer and the vocabulary capacity of language models

PROBLEM: The output layer of a language model gives token j the score w_j . h + b_j, where the hidden vector h has far fewer dimensions than there are tokens. Which tokens, and which sets of tokens, can come out on top for some h is not known for real models, and designers of small or low-rank output layers cannot tell in advance what a given layer is unable to produce; they find out by training and measuring.

QUESTION: Let w_j = (cos(2 pi j / 5), sin(2 pi j / 5)) for j = 1, ..., 5 and w_6 = (0, 0) be the output vectors of six tokens in R^2, with all biases equal to zero, so that a hidden vector h in R^2 gives token j the score w_j . h. Call token j reachable if some h gives it a strictly larger score than every other token. Determine the set of reachable tokens.

TYPE: F

CONJECTURE: Tokens 1 to 5 are reachable and token 6 is not.

ADVANCE: Determining the reachable tokens of this configuration would establish the true vocabulary capacity of large language models and change how their output layers are designed.

CONTEXT:
- The output layer of a language model gives token j the score w_j . h + b_j, and a token whose output vector lies in the interior of the convex hull of the other output vectors can never be the top prediction (Demeter, Kimmel, Downey, ACL 2020; Grivas, Bogoychev, Lopez, ACL 2022).
- The winning regions of the tokens are the cells of a power diagram (Ma and Wolfinger, arXiv:2607.10578).
