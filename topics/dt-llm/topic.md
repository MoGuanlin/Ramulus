## Topic
Delaunay-type structures and large neural models

## Reviewer
a senior researcher who works on both geometric algorithms and large neural models

## Summary
The topic is the use of Delaunay-type structures (Delaunay triangulations and graphs, Voronoi diagrams and power diagrams of any order, regular triangulations, convex hulls, k-sets, simplices and barycentric coordinates) to analyse, certify, compress, compare, constrain and align what large neural models compute and store: language models, embedding models and vision-language models. The practices it touches are training, compressing, serving, searching, aligning, evaluating and debugging large models, and geometric software. Its fields are computational geometry and the study of large-model representations. Top venues: SoCG, SODA, STOC, FOCS, NeurIPS, ICML, ICLR, SIGIR, ACL.

## Fit
Defining ingredient: a Delaunay-type structure, that is, a Delaunay triangulation or graph, a Voronoi or power diagram of any order, a regular triangulation, a convex hull, k-sets, or simplices and barycentric coordinates. The question must need the geometric object itself: the cells of a diagram and their adjacency, which k-sets exist, the faces of a hull, the simplices of a triangulation. Generic substitutes: for each point the list of its k nearest neighbours (a k-nearest-neighbour graph), or the pairwise similarities. A question that keeps its content when the structure is replaced by one of these fails this test. Required link: large neural models. There must be an identifiable practice, system or claim on the large-model side, named with a source, that the answer would change, support or refute, and the facts given about it must be correct. The usual ways of failing: a geometry question with a decorative mention of large models, and a machine-learning question in which the geometric structure is incidental.

## Reality check
The systems this topic is about hold between 10^4 and 10^9 vectors in dimension 10^2 to 10^4, select the top k of them for k up to about 1000, and store each vector in a few dozen to a few thousand bytes; this is what "real scale" means below. In detail: a vocabulary has 3x10^4 to 3x10^5 tokens, and the hidden dimension is 768 to 8192. A retrieval index holds 10^5 to 10^9 document vectors of 256 to 4096 dimensions and returns the top 10 to 1000; a vector is stored in 32 to 4096 bytes (1024 dimensions in half precision take 2048 bytes, and the same vector at one bit per dimension takes 128). An attention head scores 10^3 to 10^6 keys of dimension 64 to 256, and sparse variants keep 16 to 1024 of them. A mixture-of-experts layer routes each token to the top 1 to 8 of 8 to 256 experts. A representation cloud has 10^3 to 10^7 points in dimension 10^2 to 10^4. The failures to look for on this topic are a structure that is complete or empty at that scale (the full Delaunay graph of a point cloud in hundreds of dimensions is complete or nearly so) and an algorithm slower than the exhaustive scan it is meant to replace. A question that fails in this way can sometimes be restated where the structure is not degenerate: on the power diagram that the system's own scores define, or on the cells that real queries reach.

## Sources
The topic sits between two literatures, so search both. Computational and discrete geometry: arXiv cs.CG, DBLP, SoCG, SODA, Discrete & Computational Geometry, Computational Geometry: Theory and Applications, and the open-problem lists of CCCG, EuroCG, SoCG and Dagstuhl seminars. Machine learning: arXiv cs.LG, cs.CL and cs.IR, NeurIPS, ICML, ICLR, ACL, EMNLP, SIGIR, TMLR, OpenReview.

## Other names
The two sides often use different words for the same thing: power diagram, Laguerre diagram and maximum inner product search; k-set, order-k Voronoi cell and top-k retrieval; neighbourly polytope and convex position. The geometric vocabulary: Delaunay, Voronoi, power or Laguerre diagram, order-k diagram, regular triangulation, k-set, neighbourly polytope, protection. The machine-learning vocabulary: embedding, representation, kNN graph, maximum inner product search, softmax, top-k, retrieval, intrinsic dimension. Neighbouring objects for which the same question may already be answered: k-nearest-neighbour graphs, Gabriel and relative-neighbourhood graphs, other proximity graphs, and inner-product search under another name.

## Usual failures
A geometry puzzle with a sentence about language models attached. A claim about "semantics" or "semantic structure" that no proof or computation could settle. A proposal that only builds a Delaunay graph and feeds it to a graph neural network. A structure that is complete, empty or impossible to compute once the numbers of a real system are put in, such as the full Delaunay graph of a point cloud in hundreds of dimensions. A geometric structure that nearest neighbours could replace.

## Tools
numpy and scipy are enough for most checks. scipy.spatial.Delaunay and ConvexHull work up to about 8 dimensions. Whether a pair is a Delaunay edge, and whether a set can be the top k of some query, are small linear programs in any dimension. For an experiment on real representations, the token-embedding matrix of an open model can be read from its weight file without a deep-learning framework, and published word vectors can be used as they are.

## Kinds
Theory questions are the main line of this topic. An empirical hypothesis suits it when an experiment on public models, public corpora or fully specified synthetic data would decide something that practice needs to know.
