# Programs for "A direct proof of the exact stretch factor of planar Delaunay triangulations"

The programs verify the inequalities that Section 8 of the paper lists. They use interval arithmetic
(the ball arithmetic of the library Arb through python-flint). An inequality counts as proved only if it
holds for all numbers in the resulting intervals. Floating-point numbers are used only to choose points
at which something is tested.

    pip install python-flint
    python -I verify.py            # all statements, about four minutes on 4 processors
    python -I verify.py 8          # the same with 8 processes

The program prints one line for each statement, with its number in the paper, and ends with
"all proved". The exit code is 0 in this case and 1 otherwise.

| file | content |
|---|---|
| `solution.py` | the solution V of the differential equation (4.5) and the angle beta, with their derivatives, as Taylor polynomials with error bounds (Section 8.1) |
| `functions.py` | the functions of Sections 4 to 6 on boxes, their derivatives, and the subdivision of boxes |
| `contact.py` | Proposition 4.3, the point of contact (Section 8.2) |
| `checks.py` | the inequalities of Table 4 (Section 8.3) |
| `signs.py` | Lemma 6.8 and Proposition 6.7 (Section 8.4) |
| `verify.py` | runs everything |
