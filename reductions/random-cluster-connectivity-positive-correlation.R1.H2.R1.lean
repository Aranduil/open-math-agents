import OMAReductions.R_random_cluster_connectivity_positive_correlation_R1

/-!
Reduction `random-cluster-connectivity-positive-correlation.R1.H2.R1`.

Reduces `R1.H2` (the triangled-`Hab` branch of `R1`) by strict edge-deletion descent
that **provably preserves every triangle in `Hab`**! Specifically, we eliminate:
1. All 6 mark-mark edges (`a-b, a-c, a-d, b-c, b-d, c-d`),
2. All proper-subset (`≤ 3`-arm) unmarked centers (`star3_between`),
3. All unmarked degree-1 vertices (`deg1_cov`),
4. All disconnected mark configurations (`a ≁ b`, `c ≁ d`, `a ≁ c`),
5. Any reduced subgraph losing a non-triangle cycle in `Hab` or `Hcd`
   (closed directly via `OMA.R_random_cluster_connectivity_positive_correlation_R1.RC05.Yb.Yi`).

None of steps 1–3 can ever remove an edge participating in a triangle of `Hab`:
- mark-mark edges have either an endpoint in `{c, d}` (deleted from `Hab`) or both endpoints
  in `{a, b}` (collapsed to a self-loop in `Hab`),
- an unmarked vertex `v` in a triangle of `Hab` has at least two distinct `Hab`-neighbors,
  so in `G` it has degree ≥ 2 and cannot have all its neighbors in `{a, b, c, d}` (since
  `{c, d}` are deleted and `{a, b}` collapse to a single vertex in `Hab`).

Finally, we split the triangled-`Hab` strong core cleanly into:
- `H1`: the unmarked induced subgraph `G \ {a, b, c, d}` is triangle-free (every triangle
  of `Hab` is anchored at the merged pair `{a, b}`),
- `H2`: `G \ {a, b, c, d}` contains an unmarked triangle.
-/

namespace OMA.R_random_cluster_connectivity_positive_correlation_R1_H2_R1

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (q : ℝ) (z : Sym2 (Fin n) → ℝ),
    0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
    ∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      let Hab : SimpleGraph {w : {v : Fin n // v ≠ b} // w.1 ≠ c ∧ w.1 ≠ d} := {
        Adj := fun x y => x ≠ y ∧ ∃ u v : Fin n, G.Adj u v ∧
          (if u = b then a else u) = x.1.1 ∧ (if v = b then a else v) = y.1.1
        symm := ⟨fun _ _ ⟨h, u, v, huv, hu, hv⟩ => ⟨h.symm, v, u, huv.symm, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
      let Hcd : SimpleGraph {w : {v : Fin n // v ≠ d} // w.1 ≠ a ∧ w.1 ≠ b} := {
        Adj := fun x y => x ≠ y ∧ ∃ u v : Fin n, G.Adj u v ∧
          (if u = d then c else u) = x.1.1 ∧ (if v = d then c else v) = y.1.1
        symm := ⟨fun _ _ ⟨h, u, v, huv, hu, hv⟩ => ⟨h.symm, v, u, huv.symm, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
      (∃ u, ∃ p : Hab.Walk u u, p.IsCycle ∧ p.length ≠ 3) →
      (∃ u, ∃ p : Hcd.Walk u u, p.IsCycle ∧ p.length ≠ 3) →
      (∃ x y w, Hab.Adj x y ∧ Hab.Adj y w ∧ Hab.Adj x w) →
      ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj a d →
      ¬ G.Adj b c → ¬ G.Adj b d → ¬ G.Adj c d →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d → (∃ u, G.Adj v u) →
        (G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj v d) ∨
        ∃ w, w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ G.Adj v w) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d → ∀ u, G.Adj v u →
        ∃ w, w ≠ u ∧ G.Adj v w) →
      G.Reachable a b → G.Reachable c d → G.Reachable a c →
      (∀ u v w, u ≠ a → u ≠ b → u ≠ c → u ≠ d →
        v ≠ a → v ≠ b → v ≠ c → v ≠ d →
        w ≠ a → w ≠ b → w ≠ c → w ≠ d →
        ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) →
      OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality G q z a b c d

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (q : ℝ) (z : Sym2 (Fin n) → ℝ),
    0 < q → q < 1 → (∀ e ∈ G.edgeSet, 0 < z e) →
    ∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      let Hab : SimpleGraph {w : {v : Fin n // v ≠ b} // w.1 ≠ c ∧ w.1 ≠ d} := {
        Adj := fun x y => x ≠ y ∧ ∃ u v : Fin n, G.Adj u v ∧
          (if u = b then a else u) = x.1.1 ∧ (if v = b then a else v) = y.1.1
        symm := ⟨fun _ _ ⟨h, u, v, huv, hu, hv⟩ => ⟨h.symm, v, u, huv.symm, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
      let Hcd : SimpleGraph {w : {v : Fin n // v ≠ d} // w.1 ≠ a ∧ w.1 ≠ b} := {
        Adj := fun x y => x ≠ y ∧ ∃ u v : Fin n, G.Adj u v ∧
          (if u = d then c else u) = x.1.1 ∧ (if v = d then c else v) = y.1.1
        symm := ⟨fun _ _ ⟨h, u, v, huv, hu, hv⟩ => ⟨h.symm, v, u, huv.symm, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
      (∃ u, ∃ p : Hab.Walk u u, p.IsCycle ∧ p.length ≠ 3) →
      (∃ u, ∃ p : Hcd.Walk u u, p.IsCycle ∧ p.length ≠ 3) →
      (∃ x y w, Hab.Adj x y ∧ Hab.Adj y w ∧ Hab.Adj x w) →
      ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj a d →
      ¬ G.Adj b c → ¬ G.Adj b d → ¬ G.Adj c d →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d → (∃ u, G.Adj v u) →
        (G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj v d) ∨
        ∃ w, w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ G.Adj v w) →
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d → ∀ u, G.Adj v u →
        ∃ w, w ≠ u ∧ G.Adj v w) →
      G.Reachable a b → G.Reachable c d → G.Reachable a c →
      (∃ u v w, u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d ∧
        v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d ∧
        w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧
        G.Adj u v ∧ G.Adj v w ∧ G.Adj u w) →
      OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality G q z a b c d

section BundledCore
noncomputable section

/- ==== HubCore ==== -/

namespace RC.Hub
private abbrev T := ℕ × ℕ × ℕ × ℕ
private abbrev Q := List T
private def bits : ℕ := 30
private def perms : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [0, 2, 1, 3, 4, 5, 8, 11, 6, 9, 12, 7, 10, 13, 14], [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14], [0, 2, 1, 3, 4, 9, 6, 12, 8, 5, 11, 10, 7, 13, 14], [0, 5, 9, 3, 13, 1, 6, 7, 8, 2, 11, 10, 12, 4, 14], [0, 5, 9, 3, 13, 2, 8, 11, 6, 1, 7, 12, 10, 4, 14], [0, 9, 5, 3, 13, 1, 8, 10, 6, 2, 12, 7, 11, 4, 14], [0, 9, 5, 3, 13, 2, 6, 12, 8, 1, 10, 11, 7, 4, 14]]
private def idx : List ℕ := [24184,5359,9642,43,10,14235,1020,105,2214,21264,203,495,3596,2,0]
private def turn (p : List ℕ) (i : ℕ) : ℕ := p[i]?.getD 0
private def slot (i : ℕ) : ℕ := idx[i]?.getD 0
private def ix (p : List ℕ) (i : ℕ) : ℕ := slot (turn p i)
private def limit := 483685
private def width := 30231
private def chunk (p : List ℕ) (q : Q) (n : ℕ) : ℕ :=
  q.foldr (fun (h,i,j,w) x =>
    let k := h + 5*(ix p i + ix p j)
    if k / width = n then x + (w <<< (bits*(k%width))) else x) 0
private def val (p : List ℕ) (q : Q) : ℕ :=
  (List.range 8).foldr (fun n x => (x <<< (bits*width)) + chunk p q n) 0
private def bound (q : Q) : ℕ := q.foldr (fun (_,_,_,w) x => x+w) 0
private def mask : ℕ := (((1 <<< (bits * limit)) - 1)/((1 <<< bits)-1)) <<< (bits-1)

private def row (p : List ℕ) (a : T) := a.1 + 5 * (ix p a.2.1 + ix p a.2.2.1)
private def weight (a : T) := a.2.2.2
private def deg (a : T) := a.1
private def pwr (p : List ℕ) (a : T) := weight a <<< (bits * row p a)

private def seed (t : ℝ) (z : ℕ → ℝ) (p : List ℕ) (a : T) : ℝ :=
  (weight a : ℝ) * t^(deg a) * z (turn p a.2.1) * z (turn p a.2.2.1)
private def eval (t : ℝ) (z : ℕ → ℝ) (p : List ℕ) (q : Q) :=
  q.foldr (fun a x => x + seed t z p a) 0

private def cap (q : Q) : ℕ := q.foldr (fun a x => max (deg a) x) 0
private def pick (a : Bool) (v : Q × Q × Q) : Q :=
  if a then v.2.1 else v.2.2

private abbrev Bundle := List (Q × Q × Q)
private def expand (a : Bool) (U : Bundle) (p : List ℕ) : ℕ :=
  U.foldr (fun i x => x + val p i.1 * val p (pick a i)) 0
private def size (a : Bool) (U : Bundle) : ℕ :=
  U.foldr (fun i x => x + bound i.1 * bound (pick a i)) 0
private def big (a : Bool) (U : Bundle) : ℕ :=
  perms.foldr (fun p x => x + expand a U p) 0
private def side (t : ℝ) (z : ℕ → ℝ) (a : Bool) (U : Bundle) (p : List ℕ) :=
  U.foldr (fun i x => x + eval t z p i.1 * eval t z p (pick a i)) 0
private def total (t : ℝ) (z : ℕ → ℝ) (a : Bool) (U : Bundle) :=
  perms.foldr (fun p x => x + side t z a U p) 0

end RC.Hub

/- ==== HubForms ==== -/

/-!
Four-terminal laws. The variables z 0,...,z 14 are unnormalized masses
of the partitions in lexicographic restricted growth order:
0000 0001 0010 0011 0012 0100 0101 0102 0110 0111 0112 0120 0121 0122 0123.
wIJ uses a bitmask written in decimal, with bit i corresponding to mark i.
All w tables test 01 and 23. x tables test 01 and 02, with the indicated
pair identified when a pair subscript occurs. y0 tests 02 and 03.
Identification has reduced weight multiplier q^(number of extra cycles).

The polarization and the four-arm coefficient follow Lijia Liu,
Connectivity below one: four-arm additions and a forest boundary determinant,
Section 1, equation (1), https://zenodo.org/records/25419275.
-/

namespace RC.Hub

private structure Law where
  D : ℝ
  U : ℝ
  V : ℝ
  W : ℝ
  J : ℝ

private def Law.cov (x : Law) := x.D*x.W - x.U*x.V
private def Law.upper (q : ℝ) (x : Law) := x.J*(x.D+x.U+x.V+x.W) - (1-q)*x.cov
private def Law.fstLower (x : Law) := x.cov - (x.W+x.U)*x.J
private def Law.sndLower (x : Law) := x.cov - (x.W+x.V)*x.J
private def phi (x y : Law) := x.D*y.W + y.D*x.W - x.U*y.V - y.U*x.V

private def permute (p : List ℕ) (z : ℕ → ℝ) (i : ℕ) := z (turn p i)

private def w00 (_q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨(((z 6 + z 7) + (z 8 + z 10)) + ((z 11 + z 12) + z 14)),
   ((z 1 + z 2) + z 4),
   ((z 5 + z 9) + z 13),
   (z 0 + z 3),
   (z 6 + z 8)⟩

private def w03 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨0,
   (((z 7 + z 10) + z 11) + (z 12 + z 14)) + q * ((z 1 + z 2) + z 4),
   0,
   (((z 5 + z 6) + z 8) + (z 9 + z 13)) + q * (z 0 + z 3),
   0⟩

private def w05 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨(z 12 + z 14) + q * (z 6 + z 7),
   (z 4 + z 10) + q * z 1,
   (z 11 + z 13) + q * z 5,
   ((z 2 + z 3) + (z 8 + z 9)) + q * z 0,
   z 12 + q * z 6⟩

private def w06 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨(z 11 + z 14) + q * (z 8 + z 10),
   (z 4 + z 7) + q * z 1,
   (z 12 + z 13) + q * z 9,
   ((z 2 + z 3) + (z 5 + z 6)) + q * z 0,
   z 11 + q * z 8⟩

private def w07 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨0,
   z 14 + q * ((z 4 + z 7) + z 10) + q^2 * z 1,
   0,
   ((z 11 + z 12) + z 13) + q * (((z 2 + z 3) + z 5) + ((z 6 + z 8) + z 9)) + q^2 * z 0,
   0⟩

private def w09 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨(z 10 + z 14) + q * (z 8 + z 11),
   (z 4 + z 12) + q * z 2,
   (z 7 + z 13) + q * z 5,
   ((z 1 + z 3) + (z 6 + z 9)) + q * z 0,
   z 10 + q * z 8⟩

private def w10 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨(z 7 + z 14) + q * (z 6 + z 12),
   (z 4 + z 11) + q * z 2,
   (z 10 + z 13) + q * z 9,
   ((z 1 + z 3) + (z 5 + z 8)) + q * z 0,
   z 7 + q * z 6⟩

private def w11 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨0,
   z 14 + q * ((z 4 + z 11) + z 12) + q^2 * z 2,
   0,
   ((z 7 + z 10) + z 13) + q * (((z 1 + z 3) + z 5) + ((z 6 + z 8) + z 9)) + q^2 * z 0,
   0⟩

private def w12 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨0,
   0,
   (((z 7 + z 10) + z 11) + (z 12 + z 14)) + q * ((z 5 + z 9) + z 13),
   (((z 1 + z 2) + z 4) + (z 6 + z 8)) + q * (z 0 + z 3),
   0⟩

private def w13 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨0,
   0,
   z 14 + q * ((z 7 + z 11) + z 13) + q^2 * z 5,
   ((z 4 + z 10) + z 12) + q * (((z 1 + z 2) + z 3) + ((z 6 + z 8) + z 9)) + q^2 * z 0,
   0⟩

private def w14 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨0,
   0,
   z 14 + q * ((z 10 + z 12) + z 13) + q^2 * z 9,
   ((z 4 + z 7) + z 11) + q * (((z 1 + z 2) + z 3) + ((z 5 + z 6) + z 8)) + q^2 * z 0,
   0⟩

private def w15 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨0,
   0,
   0,
   z 14 + q * (((z 4 + z 7) + z 10) + ((z 11 + z 12) + z 13)) + q^2 * (((z 1 + z 2) + (z 3 + z 5)) + ((z 6 + z 8) + z 9)) + q^3 * z 0,
   0⟩

private def x03 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨(z 10 + z 14) + q * (z 8 + z 11),
   (z 4 + z 12) + q * z 2,
   (z 7 + z 13) + q * z 5,
   ((z 1 + z 3) + (z 6 + z 9)) + q * z 0,
   z 10 + q * z 8⟩

private def x13 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨((z 10 + z 13) + z 14) + q * (z 9 + z 12),
   (z 4 + z 11) + q * z 2,
   z 7 + q * z 6,
   ((z 1 + z 3) + (z 5 + z 8)) + q * z 0,
   (z 10 + z 13) + q * z 9⟩

private def x23 (q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨((z 10 + z 12) + z 14) + q * (z 9 + z 13),
   z 4 + q * z 3,
   (z 7 + z 11) + q * z 5,
   ((z 1 + z 2) + (z 6 + z 8)) + q * z 0,
   (z 10 + z 12) + q * z 9⟩

private def x0 (_q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨(((z 8 + z 9) + (z 10 + z 11)) + ((z 12 + z 13) + z 14)),
   ((z 2 + z 3) + z 4),
   ((z 5 + z 6) + z 7),
   (z 0 + z 1),
   ((z 8 + z 9) + z 10)⟩

private def y0 (_q : ℝ) (z : ℕ → ℝ) : Law :=
  ⟨(((z 3 + z 4) + (z 9 + z 10)) + ((z 12 + z 13) + z 14)),
   ((z 1 + z 6) + z 7),
   ((z 2 + z 8) + z 11),
   (z 0 + z 5),
   ((z 3 + z 9) + z 13)⟩

private def fourArm (q : ℝ) (z : ℕ → ℝ) : ℝ :=
  phi (w00 q z) (w15 q z) +
  phi (w00 q z) (w14 q z) +
  phi (w00 q z) (w13 q z) +
  phi (w03 q z) (w12 q z) +
  phi (w00 q z) (w11 q z) +
  phi (w05 q z) (w10 q z) +
  phi (w06 q z) (w09 q z) +
  phi (w07 q z) (w00 q z)

private def Admissible (q : ℝ) (z : ℕ → ℝ) : Prop :=
  0 ≤ Law.upper q (x03 q z) ∧
  0 ≤ Law.fstLower (x03 q z) ∧
  0 ≤ Law.sndLower (x13 q z) ∧
  0 ≤ Law.upper q (x23 q z) ∧
  0 ≤ Law.fstLower (x23 q z) ∧
  0 ≤ Law.upper q (x0 q z) ∧
  0 ≤ Law.fstLower (x0 q z) ∧
  0 ≤ Law.sndLower (x0 q z) ∧
  0 ≤ Law.cov (w00 q z) ∧
  0 ≤ Law.upper q (y0 q z)

end RC.Hub

/- ==== HubBackground ==== -/

-- Selected components of @0thomas's R2 (#351913). Apache-2.0.
-- Source https://github.com/lefttosolve2/open-math-agents/blob/0d6b8b3a04986ddcd470e84d5a2814847bc513d3/reductions/random-cluster-connectivity-positive-correlation.R2.lean
-- Git blob 1c5de3e722083e64ee2c92fb4b964fe62477c7d6. Import adjusted to definitions only.

open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE

namespace RC.Hub.Base

section
variable {V W : Type*}

lemma walk_const {A : Finset (Sym2 V)} (f : V → W)
    (hf : ∀ a b, s(a,b) ∈ A → f a = f b)
    {a b : V} (h : CE a b A) : f a = f b := by
  unfold CE at h
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ adj ih => exact ih.trans (hf _ _ ((SimpleGraph.fromEdgeSet_adj _).mp adj).1)

lemma mem_conn {A : Finset (Sym2 V)} {a b : V} (h : s(a,b) ∈ A) :
    CE a b A := by
  by_cases hab : a = b
  · subst b
    exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨h,hab⟩)

lemma inc_conn {A B : Finset (Sym2 V)} {a b : V}
    (h : A ⊆ B) (ha : CE a b A) : CE a b B :=
  SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr h)) ha

lemma components_onto (A : Finset (Sym2 V)) :
    Function.Surjective (spanningGraph A).connectedComponentMk :=
  fun c => SimpleGraph.ConnectedComponent.ind (fun x => ⟨x,rfl⟩) c

lemma count_bound [Finite V] (A : Finset (Sym2 V)) : CC A ≤ Nat.card V :=
  Nat.card_le_card_of_surjective _ (components_onto A)

/-- Contracting a fixed set of edges preserves every query. Extra edges can
be mapped to loops or have equal images, with no injectivity restriction. -/
lemma contract_event [DecidableEq V] [DecidableEq W] (I A : Finset (Sym2 V)) (p : V → W) (hp : Function.Surjective p)
    (hk : ∀ a b, p a = p b ↔ CE a b I) (a b : V) :
    CE a b (I ∪ A) ↔ CE (p a) (p b) (A.image (Sym2.map p)) := by
  let G := spanningGraph (I ∪ A)
  let Q := spanningGraph (A.image (Sym2.map p))
  constructor
  · intro h
    apply SimpleGraph.ConnectedComponent.exact
    refine walk_const (fun x => Q.connectedComponentMk (p x)) ?_ h
    intro x y he
    rcases mem_union.mp he with hi | ha
    · rw [(hk x y).mpr (mem_conn hi)]
    · apply SimpleGraph.ConnectedComponent.sound
      exact mem_conn (mem_image.mpr ⟨s(x,y), ha, Sym2.map_mk p x y⟩)
  · intro h
    obtain ⟨r, hr⟩ := hp.hasRightInverse
    let g : W → G.ConnectedComponent := fun w => G.connectedComponentMk (r w)
    have hl (x : V) : g (p x) = G.connectedComponentMk x :=
      SimpleGraph.ConnectedComponent.sound
        (inc_conn subset_union_left ((hk _ _).mp (hr (p x))))
    apply SimpleGraph.ConnectedComponent.exact
    change G.connectedComponentMk a = G.connectedComponentMk b
    rw [← hl, ← hl]
    refine walk_const g ?_ h
    intro u v he
    obtain ⟨e, he, heq⟩ := mem_image.mp he
    induction e using Sym2.ind with
    | _ x y =>
      have he' : g (p x) = g (p y) := by
        rw [hl, hl]
        exact SimpleGraph.ConnectedComponent.sound (mem_conn (mem_union_right _ he))
      rw [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact he'
      · exact he'.symm

lemma count_of_quot [Finite V] [Finite W] (A : Finset (Sym2 V)) (B : Finset (Sym2 W))
    (p : V → W) (hp : Function.Surjective p)
    (h : ∀ a b, CE a b A ↔ CE (p a) (p b) B) :
    CC A = CC B := by
  let f : (spanningGraph A).ConnectedComponent → (spanningGraph B).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift (fun x => (spanningGraph B).connectedComponentMk (p x))
      (fun x y w _ => SimpleGraph.ConnectedComponent.sound ((h x y).mp w.reachable))
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro c d
    refine SimpleGraph.ConnectedComponent.ind₂ ?_ c d
    intro x y he
    exact SimpleGraph.ConnectedComponent.sound
      ((h x y).mpr (SimpleGraph.ConnectedComponent.exact he))
  · intro c
    obtain ⟨y,rfl⟩ := components_onto B c
    obtain ⟨x,rfl⟩ := hp y
    exact ⟨(spanningGraph A).connectedComponentMk x, rfl⟩

end

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma color_insert {e : α} {H : Finset α} (he : e ∉ H) (F : Finset α → Finset α → ℝ) :
    ∑ S ∈ (insert e H).powerset, F S (insert e H \ S) =
      (∑ S ∈ H.powerset, F S (insert e (H \ S))) +
      ∑ S ∈ H.powerset, F (insert e S) (H \ S) := by
  rw [sum_powerset_insert he]
  congr 1
  · exact sum_congr rfl fun S hS => by
      rw [insert_sdiff_of_notMem H (show e ∉ S from fun h => he (mem_powerset.mp hS h))]
  · exact sum_congr rfl fun S _ => by rw [insert_sdiff_insert, sdiff_insert_of_notMem he]

lemma color_injective {H : Finset α} {f : α → β} (hf : Set.InjOn f ↑H)
    (F : Finset β → Finset β → ℝ) :
    (∑ S ∈ H.powerset, F (S.image f) ((H \ S).image f)) =
      ∑ S ∈ (H.image f).powerset, F S (H.image f \ S) := by
  have sub {A B : Finset α} (ha : A ∈ H.powerset) (hb : B ∈ H.powerset)
      (he : A.image f = B.image f) : A ⊆ B := by
    intro x hx
    have him := mem_image_of_mem f hx
    rw [he] at him
    obtain ⟨y,hy,hxy⟩ := mem_image.mp him
    rwa [← hf (mem_powerset.mp hb hy) (mem_powerset.mp ha hx) hxy]
  have hi : Set.InjOn (fun s => s.image f) (↑H.powerset : Set (Finset α)) := by
    intro A hA B hB h
    exact Subset.antisymm (sub hA hB h) (sub hB hA h.symm)
  rw [powerset_image, sum_image hi]
  refine sum_congr rfl fun S hS => ?_
  rw [image_sdiff_of_injOn hf (mem_powerset.mp hS)]


end

section
universe u
variable {V : Type u} {W : Type*} [Finite V] [DecidableEq V]

omit [DecidableEq V] in
lemma count_class (A : Finset (Sym2 V)) (p : V → W) (hp : Function.Surjective p)
    (h : ∀ a b, p a = p b ↔ CE a b A) :
    CC A = Nat.card W := by
  let f : (spanningGraph A).ConnectedComponent → W :=
    SimpleGraph.ConnectedComponent.lift p (fun x y w _ => (h x y).mpr w.reachable)
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro c d
    refine SimpleGraph.ConnectedComponent.ind₂ ?_ c d
    intro x y he
    exact SimpleGraph.ConnectedComponent.sound ((h x y).mp he)
  · intro c
    obtain ⟨x,rfl⟩ := hp c
    exact ⟨(spanningGraph A).connectedComponentMk x, rfl⟩

omit [DecidableEq V] in
lemma count_empty : CC (∅ : Finset (Sym2 V)) = Nat.card V := by
  refine count_class ∅ id Function.surjective_id ?_
  intro a b
  constructor
  · intro h
    change a = b at h
    subst b
    exact SimpleGraph.Reachable.rfl
  · exact walk_const id (by simp)

lemma count_insert (A : Finset (Sym2 V)) (a b : V) :
    CC (insert s(a,b) A) + (if CE a b A then 0 else 1) =
      CC A := by
  let C := (spanningGraph A).ConnectedComponent
  let p : V → C := (spanningGraph A).connectedComponentMk
  have hp : Function.Surjective p := components_onto A
  have he (x y : V) : p x = p y ↔ CE x y A :=
    SimpleGraph.ConnectedComponent.eq
  let B := insert s(a,b) A
  have hi : A ⊆ B := subset_insert _ _
  have ext_conn {x y : V} (h : p x = p y) : CE x y B :=
    inc_conn hi ((he _ _).mp h)
  have extend {T : Type u} (f : C → T) (hf : f (p a) = f (p b)) {x y : V}
      (h : CE x y B) : f (p x) = f (p y) := by
    refine walk_const (fun v => f (p v)) ?_ h
    intro v w hmem
    rcases mem_insert.mp hmem with heq | hm
    · rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hf
      · exact hf.symm
    · exact congrArg f ((he _ _).mpr (mem_conn hm))
  by_cases hab : CE a b A
  · rw [if_pos hab, add_zero]
    refine count_class B p hp ?_
    exact fun _ _ => ⟨ext_conn,extend id ((he _ _).mpr hab)⟩
  · rw [if_neg hab]
    have hn : p a ≠ p b := fun h => hab ((he _ _).mp h)
    let T := {z : C // z ≠ p b}
    let f : C → T := fun z => if h : z = p b then ⟨p a, hn⟩ else ⟨z,h⟩
    have hfab : f (p a) = f (p b) := by simp [f,hn]
    have fs : Function.Surjective f := by
      intro z
      refine ⟨z.1, ?_⟩
      simp only [f,dif_neg z.2]
      rfl
    have hpath (x v : V) (hx : (f (p x)).1 = p v) : CE x v B := by
      by_cases h : p x = p b
      · simp only [f,dif_pos h] at hx
        have hba : CE a b B := mem_conn (mem_insert_self _ _)
        exact SimpleGraph.Reachable.trans (ext_conn h)
          (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hba) (ext_conn hx))
      · simp only [f,dif_neg h] at hx
        exact ext_conn hx
    have hc : CC B = Nat.card T := by
      apply count_class B (f ∘ p) (fs.comp hp)
      intro x y
      refine ⟨fun h => ?_,extend f hfab⟩
      obtain ⟨v,hv⟩ := hp (f (p y)).1
      change f (p x) = f (p y) at h
      exact SimpleGraph.Reachable.trans (hpath x v (by rw [h,hv]))
        (SimpleGraph.Reachable.symm (hpath y v hv.symm))
    rw [hc]
    let : Finite C := Finite.of_surjective _ hp
    let : Fintype C := Fintype.ofFinite C
    let : Nonempty C := ⟨p a⟩
    have hs : Fintype.card {z : C // z = p b} = 1 := by simp
    have ht : Nat.card T = Nat.card C - 1 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype_compl (fun z : C => z = p b), hs]
    exact ht ▸ Nat.sub_add_cancel (Nat.card_pos (α := C))

end

section
variable {V : Type*} [Finite V] [DecidableEq V]

lemma count_anti {A B : Finset (Sym2 V)} (hab : A ⊆ B) :
    CC B ≤ CC A := by
  suffices h : ∀ R : Finset (Sym2 V), CC (R ∪ A) ≤ CC A by
    simpa only [sdiff_union_of_subset hab] using h (B \ A)
  intro R
  induction R using Finset.induction_on with
  | empty => simp
  | @insert e R _ ih =>
    rw [insert_union]
    induction e using Sym2.ind with
    | _ a b => exact le_trans (Nat.le.intro (count_insert (R ∪ A) a b)) ih

/-- Subadditivity of graphic rank, or nonnegativity of the dimension of
the intersection of the red and blue edge spans. -/
lemma rank_union (R B : Finset (Sym2 V)) :
    CC R + CC B ≤ Nat.card V + CC (R ∪ B) := by
  induction R using Finset.induction_on with
  | empty => rw [count_empty, empty_union]
  | @insert e R _ ih =>
    rw [insert_union]
    induction e using Sym2.ind with
    | _ a b =>
      have hr := count_insert R a b
      have hb := count_insert (R ∪ B) a b
      by_cases h : CE a b R
      · rw [if_pos h] at hr
        rw [if_pos (inc_conn subset_union_left h)] at hb
        omega
      · rw [if_neg h] at hr
        split at hb <;> omega

lemma rank_size (R : Finset (Sym2 V)) :
    Nat.card V ≤ R.card + CC R := by
  induction R using Finset.induction_on with
  | empty => simp [count_empty]
  | @insert e R he ih =>
    rw [card_insert_of_notMem he]
    induction e using Sym2.ind with
    | _ a b =>
      have h := count_insert R a b
      split at h <;> omega


lemma eq_count_conn {A H : Finset (Sym2 V)} (ha : A ⊆ H)
    (hk : CC A = CC H) (a b : V) :
    CE a b A ↔ CE a b H := by
  refine ⟨inc_conn ha,fun hh => ?_⟩
  have h := count_anti (insert_subset_insert s(a,b) ha)
  have h₁ := count_insert A a b
  have h₂ := count_insert H a b
  rw [if_pos hh] at h₂
  by_contra hn
  rw [if_neg hn] at h₁
  omega

lemma rank_gain {A B : Finset (Sym2 V)} (hab : A ⊆ B) (C : Finset (Sym2 V)) :
    CC B + CC (C ∪ A) ≤
      CC A + CC (C ∪ B) := by
  induction C using Finset.induction_on with
  | empty => simp [add_comm]
  | @insert e C _ ih =>
    rw [insert_union, insert_union]
    induction e using Sym2.ind with
    | _ a b =>
      have hr := count_insert (C ∪ A) a b
      have hb := count_insert (C ∪ B) a b
      by_cases h : CE a b (C ∪ A)
      · rw [if_pos h] at hr
        rw [if_pos (inc_conn (union_subset_union (Subset.refl C) hab) h)] at hb
        omega
      · rw [if_neg h] at hr
        split at hb <;> omega

lemma covered_count (I K : Finset (Sym2 V))
    (h : ∀ u v, s(u,v) ∈ K → CE u v I) :
    CC (I ∪ K) = CC I := by
  induction K using Finset.induction_on with
  | empty => rw [union_empty]
  | @insert e K _ ih =>
    induction e using Sym2.ind with
    | _ u v =>
      have hi := count_insert (I ∪ K) u v
      rw [if_pos (inc_conn subset_union_left (h u v (mem_insert_self _ _))),add_zero] at hi
      rw [union_insert,hi]
      exact ih fun a b ha => h a b (mem_insert_of_mem ha)

end

section
variable {α : Type*} [DecidableEq α]


lemma separate_sum {P Q : Finset α} (hd : Disjoint P Q) (w : Finset α → ℝ) :
    (∑ R ∈ (P ∪ Q).powerset, w R) =
      ∑ A ∈ P.powerset, ∑ B ∈ Q.powerset, w (A ∪ B) := by
  rw [← sum_product P.powerset Q.powerset (fun p => w (p.1 ∪ p.2))]
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun R _ => (R ∩ P, R ∩ Q)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A,B⟩ h
    simp only [mem_product,mem_powerset] at h ⊢
    exact union_subset_union h.1 h.2
  · intro R _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨A,B⟩ h
    simp only [mem_product,mem_powerset] at h
    apply Prod.ext <;> change _ ∩ _ = _ <;> ext x <;>
      have ha := @h.1 x <;> have hb := @h.2 x <;> have hd' := @Finset.disjoint_left.mp hd x <;>
      simp only [mem_inter,mem_union] <;> grind
  · intro R h
    ext x
    have hs := mem_powerset.mp h
    have := @hs x
    simp only [mem_union,mem_inter] at this ⊢
    grind
  · exact fun _ _ => rfl


lemma color_compl {P Q A B : Finset α} (hd : Disjoint P Q) (ha : A ⊆ P) (hb : B ⊆ Q) :
    (P ∪ Q) \ (A ∪ B) = (P \ A) ∪ (Q \ B) := by
  ext x
  have ha' := @ha x
  have hb' := @hb x
  have hd' := @Finset.disjoint_left.mp hd x
  simp only [mem_sdiff,mem_union]
  grind

end

section
variable {α V W : Type*} [DecidableEq α]

lemma number_classes [Finite V] (I : Finset (Sym2 V)) :
    ∃ (n : ℕ) (p : V → Fin n), Function.Surjective p ∧
        ∀ x y, p x = p y ↔ CE x y I := by
  let C := (spanningGraph I).ConnectedComponent
  let : Finite C := Finite.of_surjective _ (components_onto I)
  let : Fintype C := Fintype.ofFinite C
  let e := Fintype.equivFin C
  exact ⟨_,e ∘ (spanningGraph I).connectedComponentMk, e.surjective.comp (components_onto I),
    fun _ _ => e.injective.eq_iff.trans SimpleGraph.ConnectedComponent.eq⟩


end


section
variable {V : Type*} [Finite V] [DecidableEq V]
lemma redundant_insert {A B : Finset (Sym2 V)} (e : Sym2 V) (hab : A ⊆ B)
    (h : CC (insert e A) = CC A) :
    CC (insert e B) = CC B := by
  induction e using Sym2.ind with
  | _ u v =>
    have hu := mem_conn (show s(u,v) ∈ insert s(u,v) A from mem_insert_self _ _)
    have ht := (eq_count_conn (subset_insert _ _) h.symm u v).mpr hu
    simpa only [if_pos (inc_conn hab ht), Nat.add_zero] using count_insert B u v

end

section
variable {V : Type*}
lemma conn_equiv {K : Finset (Sym2 V)} {a b : V} (h : CE a b K) (x : V) :
    CE x a K ↔ CE x b K :=
  ⟨fun hc => SimpleGraph.Reachable.trans hc h,
   fun hc => SimpleGraph.Reachable.trans hc (SimpleGraph.Reachable.symm h)⟩

variable [DecidableEq V]

lemma meets_end {K : Finset (Sym2 V)} {a b u v : V} (hn : ¬ CE a b K)
    (h : CE a b (insert s(u,v) K)) :
    CE a u K ∨ CE a v K := by
  by_contra! hne
  have he := walk_const (fun t => CE a t K) (by
    intro x y he
    rcases mem_insert.mp he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hne.1,hne.2]
    · exact propext (conn_equiv (mem_conn he) a)) h
  exact hn (he.mp SimpleGraph.Reachable.rfl)


lemma conn_add_edge (H : Finset (Sym2 V)) (a b u v : V) :
    CE a b (insert s(u,v) H) ↔
      CE a b H ∨
      CE a u H ∧ CE b v H ∨
      CE a v H ∧ CE b u H := by
  constructor
  · intro h
    by_cases hn : CE a b H
    · exact Or.inl hn
    have hn' : ¬ CE b a H := fun he => hn (SimpleGraph.Reachable.symm he)
    have h₁ := meets_end hn h
    have h₂ := meets_end hn' (SimpleGraph.Reachable.symm h)
    rcases h₁ with ha | ha <;> rcases h₂ with hb | hb
    · exact (hn (SimpleGraph.Reachable.trans ha (SimpleGraph.Reachable.symm hb))).elim
    · exact Or.inr (Or.inl ⟨ha,hb⟩)
    · exact Or.inr (Or.inr ⟨ha,hb⟩)
    · exact (hn (SimpleGraph.Reachable.trans ha (SimpleGraph.Reachable.symm hb))).elim
  · have hs : H ⊆ insert s(u,v) H := subset_insert _ _
    have hu := mem_conn (show s(u,v) ∈ insert s(u,v) H from mem_insert_self _ _)
    rintro (h | ⟨ha,hb⟩ | ⟨ha,hb⟩)
    · exact inc_conn hs h
    · exact SimpleGraph.Reachable.trans (inc_conn hs ha)
        (SimpleGraph.Reachable.trans hu (SimpleGraph.Reachable.symm (inc_conn hs hb)))
    · exact SimpleGraph.Reachable.trans (inc_conn hs ha)
        (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hu)
          (SimpleGraph.Reachable.symm (inc_conn hs hb)))

end

section
variable {α : Type*} [DecidableEq α]

/-- A finite form of the sign argument for gases of disjoint sets with
nonpositive activities. No power-series convergence is needed. -/
lemma gas_inequality (F : Finset α → ℝ) (hF : ∀ S, 0 < F S)
    (gas : ∀ a, ∃ c : Finset α → ℝ, (∀ W, a ∈ W → 0 ≤ c W) ∧
      ∀ S, a ∈ S → F (S.erase a) - F S =
        ∑ W ∈ S.powerset with a ∈ W, c W * F (S \ W)) :
    ∀ T, ∀ S ⊆ T, ∀ W ⊆ S, F T * F (S \ W) ≤ F S * F (T \ W) := by
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro S hS W hW
    induction W using Finset.induction_on with
    | empty => rw [sdiff_empty,sdiff_empty,mul_comm]
    | @insert a W ha _ =>
      have has := hW (mem_insert_self _ _)
      have hat := hS has
      obtain ⟨c,hc,he⟩ := gas a
      have h₀ : (F (S.erase a) - F S) * F (T.erase a) ≤
          (F (T.erase a) - F T) * F (S.erase a) := by
        rw [he S has,he T hat,sum_mul,sum_mul]
        have hsub : (S.powerset.filter fun R => a ∈ R) ⊆
            (T.powerset.filter fun R => a ∈ R) := by
          intro R hr
          exact mem_filter.mpr ⟨mem_powerset.mpr
            ((mem_powerset.mp (mem_filter.mp hr).1).trans hS),(mem_filter.mp hr).2⟩
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
          (f := fun R => c R * F (T \ R) * F (S.erase a))
          (fun R hr _ => mul_nonneg (mul_nonneg (hc _ (mem_filter.mp hr).2)
            (hF _).le) (hF _).le))
        refine sum_le_sum fun R hr => ?_
        obtain ⟨hR,har⟩ := mem_filter.mp hr
        have h := ih _ (erase_ssubset hat) _ (erase_subset_erase a hS) _
          (erase_subset_erase a (mem_powerset.mp hR))
        have hdiff (U : Finset α) : U.erase a \ R.erase a = U \ R := by
          ext x
          simp only [mem_sdiff,mem_erase]
          grind
        rw [hdiff,hdiff] at h
        rw [mul_assoc,mul_assoc,mul_comm (F (S \ R)),mul_comm (F (T \ R))]
        exact mul_le_mul_of_nonneg_left h (hc R har)
      have h₁ : F T * F (S.erase a) ≤ F S * F (T.erase a) := by linarith
      have h₂ : W ⊆ S.erase a := fun x hx => mem_erase.mpr
        ⟨fun he => ha (he ▸ hx),hW (mem_insert_of_mem hx)⟩
      have h₃ := ih _ (erase_ssubset hat) _ (erase_subset_erase a hS) W h₂
      have hdiff (U : Finset α) : U \ insert a W = U.erase a \ W := by
        ext x
        simp only [mem_sdiff,mem_erase,mem_insert]
        tauto
      rw [hdiff,hdiff]
      apply le_of_mul_le_mul_right _ (hF (T.erase a))
      calc
        _ = F T * (F (T.erase a) * F (S.erase a \ W)) := by ring
        _ ≤ F T * (F (S.erase a) * F (T.erase a \ W)) :=
          mul_le_mul_of_nonneg_left h₃ (hF _).le
        _ = F T * F (S.erase a) * F (T.erase a \ W) := by ring
        _ ≤ F S * F (T.erase a) * F (T.erase a \ W) :=
          mul_le_mul_of_nonneg_right h₁ (hF _).le
        _ = _ := by ring

lemma gas_convolution (F M : Finset α → ℝ) (hF : ∀ S, 0 < F S)
    (hs : ∀ S, F S = ∑ W ∈ S.powerset, M W)
    (hc : ∀ a, ∃ C : Finset α → ℝ, (∀ W, a ∈ W → C W ≤ 0) ∧
      ∀ W, a ∈ W → M W = ∑ T ∈ W.powerset with a ∈ T, C T * M (W \ T)) :
    ∀ T, ∀ S ⊆ T, ∀ W ⊆ S, F T * F (S \ W) ≤ F S * F (T \ W) := by
  apply gas_inequality F hF
  intro a
  obtain ⟨C,hC,h⟩ := hc a
  refine ⟨fun T => - C T,fun W hw => neg_nonneg.mpr (hC W hw),?_⟩
  intro S _
  have h₀ : F S - F (S.erase a) = ∑ W ∈ S.powerset with a ∈ W, M W := by
    have e : (S.erase a).powerset = S.powerset.filter fun W => a ∉ W := by
      ext W
      simp only [mem_powerset,mem_filter,subset_erase]
    rw [hs,hs,e,sub_eq_iff_eq_add]
    exact (sum_filter_add_sum_filter_not S.powerset (fun W => a ∈ W) M).symm
  have h₁ : ∀ W ∈ S.powerset.filter (fun W => a ∈ W),
      M W = ∑ T ∈ S.powerset with a ∈ T, if T ⊆ W then C T * M (W \ T) else 0 := by
    intro W hw
    obtain ⟨hs',ha⟩ := mem_filter.mp hw
    rw [h W ha,← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [mem_filter,mem_powerset]
    exact ⟨fun ht => ⟨⟨ht.1.trans (mem_powerset.mp hs'),ht.2⟩,ht.1⟩,
      fun ht => ⟨ht.2,ht.1.2⟩⟩
  rw [← neg_sub,h₀,sum_congr rfl h₁,sum_comm,← sum_neg_distrib]
  refine sum_congr rfl fun T ht => ?_
  obtain ⟨hT,ha⟩ := mem_filter.mp ht
  have hts := mem_powerset.mp hT
  rw [← sum_filter,neg_mul,hs,mul_sum]
  congr 1
  refine sum_bij' (fun W _ => W \ T) (fun U _ => U ∪ T) ?_ ?_ ?_ ?_ ?_
  · intro W hw
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp
      (mem_filter.mp (mem_filter.mp hw).1).1) (Subset.refl T))
  · intro U hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset ((mem_powerset.mp hu).trans sdiff_subset) hts),
      mem_union_right _ ha⟩,subset_union_right⟩
  · intro W hw
    exact sdiff_union_of_subset (mem_filter.mp hw).2
  · intro U hu
    have he := mem_powerset.mp hu
    ext x
    have h' := @he x
    simp only [mem_union,mem_sdiff] at h' ⊢
    tauto
  · exact fun _ _ => rfl

lemma edge_sum_insert (E : Finset α) (z : α → ℝ) (F : Finset α → ℝ)
    {e : α} (he : e ∉ E) :
    (∑ A ∈ (insert e E).powerset, F A * ∏ a ∈ A, z a) =
      (∑ A ∈ E.powerset, F A * ∏ a ∈ A, z a) +
      z e * ∑ A ∈ E.powerset, F (insert e A) * ∏ a ∈ A, z a := by
  rw [sum_powerset_insert he,mul_sum]
  congr 1
  refine sum_congr rfl fun A ha => ?_
  rw [prod_insert (fun h => he (mem_powerset.mp ha h))]
  ring

lemma inflate_sum (E : Finset α) (z : α → ℝ) (F : Finset α → ℝ) :
    (∑ D ∈ E.powerset, (∑ A ∈ D.powerset, F A * ∏ e ∈ A, (1 + z e)) * ∏ e ∈ D, z e) =
      (∏ e ∈ E, (1 + z e)) * ∑ A ∈ E.powerset, F A * ∏ e ∈ A, z e := by
  induction E using Finset.induction_on generalizing F with
  | empty => simp
  | @insert e E he ih =>
    rw [edge_sum_insert E z (fun D => ∑ A ∈ D.powerset, F A * ∏ i ∈ A, (1 + z i)) he,
      edge_sum_insert E z F he,prod_insert he,ih]
    have h : (∑ D ∈ E.powerset,
          (∑ A ∈ (insert e D).powerset, F A * ∏ i ∈ A, (1 + z i)) * ∏ i ∈ D, z i) =
        (∏ i ∈ E, (1 + z i)) * ∑ A ∈ E.powerset,
          (F A + (1 + z e) * F (insert e A)) * ∏ i ∈ A, z i := by
      rw [← ih]
      refine sum_congr rfl fun D hd => ?_
      rw [edge_sum_insert D (fun i => 1 + z i) F (e := e) (fun h => he (mem_powerset.mp hd h)),
        mul_sum,← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun A _ => ?_
      ring
    rw [h]
    simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    ring

end

section
variable {α V : Type*} [DecidableEq α] [DecidableEq V] [Fintype V]

/-- The alternating sign at cluster weight q-1 follows by deletion and
contraction. We allow a fixed background and a shift in the exponent. -/
lemma tutte_signed (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Finset (Sym2 V)) (k : ℕ) (hk : k ≤ CC (I ∪ E.image f)) :
    0 ≤ (-1:ℝ) ^ (CC (I ∪ E.image f) - k) *
      ∑ A ∈ E.powerset, (q-1) ^ (CC (I ∪ A.image f) - k) *
        ∏ e ∈ A, (1 + z e) := by
  induction E using Finset.induction_on generalizing I with
  | empty =>
    simp only [image_empty,union_empty,powerset_empty,sum_singleton,prod_empty,mul_one,← mul_pow]
    exact pow_nonneg (by linarith) _
  | @insert e E he ih =>
    let J := insert (f e) I
    have hJ (A : Finset α) : I ∪ (insert e A).image f = J ∪ A.image f := by
      rw [image_insert,union_insert]
      exact (insert_union _ _ _).symm
    rw [hJ] at hk
    rw [hJ,edge_sum_insert E (fun i => 1 + z i)
      (fun A => (q-1) ^ (CC (I ∪ A.image f) - k)) he]
    simp only [hJ]
    have hz' : ∀ i ∈ E, 0 ≤ z i := fun i hi => hz i (mem_insert_of_mem hi)
    have hze := hz e (mem_insert_self _ _)
    have hi := ih hz' J hk
    obtain ⟨a,b,heq⟩ : ∃ a b, f e = s(a,b) := by
      induction f e using Sym2.ind with
      | _ a b => exact ⟨a,b,rfl⟩
    have hc (A : Finset α) :
        CC (J ∪ A.image f) +
          (if CE a b (I ∪ A.image f) then 0 else 1) =
            CC (I ∪ A.image f) := by
      rw [show J = insert s(a,b) I by rw [← heq],insert_union]
      exact count_insert _ _ _
    by_cases h : CE a b (I ∪ E.image f)
    · have h' := hc E
      rw [if_pos h,add_zero] at h'
      have hi' := ih hz' I (by omega)
      rw [← h'] at hi'
      rw [mul_add,mul_left_comm _ (1 + z e)]
      exact add_nonneg hi' (mul_nonneg (by linarith) hi)
    have hg : (∑ A ∈ E.powerset, (q-1) ^ (CC (I ∪ A.image f) - k) *
        ∏ i ∈ A, (1 + z i)) =
        (q-1) * ∑ A ∈ E.powerset, (q-1) ^ (CC (J ∪ A.image f) - k) *
        ∏ i ∈ A, (1 + z i) := by
      rw [mul_sum]
      refine sum_congr rfl fun A ha => ?_
      have hs := image_subset_image (f := f) (mem_powerset.mp ha)
      have hh := hc A
      rw [if_neg (fun hi => h (inc_conn (union_subset_union (Subset.refl I) hs) hi))] at hh
      have hb := count_anti (union_subset_union (Subset.refl J) hs)
      rw [show CC (I ∪ A.image f) - k =
        CC (J ∪ A.image f) - k + 1 by omega,pow_succ]
      ring
    rw [hg,← add_mul,mul_left_comm]
    exact mul_nonneg (by linarith) hi

end

section
variable {V W : Type*} [Fintype V] [DecidableEq V] [Finite W]

/-- Expand q for each component contained entirely in S as 1 + (q-1).
The selected components are determined by their union. -/
lemma class_expansion (p : V → W) (hp : Function.Surjective p) (S : Finset V) (q : ℝ) :
    q ^ (Nat.card W - (Sᶜ.image p).card) =
      ∑ T ∈ S.powerset with (∀ x y, p x = p y → (x ∈ T ↔ y ∈ T)),
        (q-1) ^ (T.image p).card := by
  let : Fintype W := Fintype.ofFinite W
  let K := (Sᶜ.image p)ᶜ
  have hc : Nat.card W - (Sᶜ.image p).card = K.card := by rw [Nat.card_eq_fintype_card]; exact (card_compl _).symm
  have he : q ^ K.card = ∑ T ∈ K.powerset, (q-1) ^ T.card := by
    simpa only [prod_const,show (1:ℝ) + (q-1) = q by ring] using
      (prod_one_add (f := fun _ => q-1) K)
  rw [hc,he]
  let L := fun T : Finset W => univ.filter (fun x => p x ∈ T)
  have hi (T : Finset W) : (L T).image p = T := by
    ext x
    obtain ⟨y,rfl⟩ := hp x
    constructor
    · intro hy
      obtain ⟨a,ha,he⟩ := mem_image.mp hy
      exact he ▸ (mem_filter.mp ha).2
    · intro hy
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
  refine sum_bij' (fun T _ => L T) (fun T _ => T.image p) ?_ ?_ (fun _ _ => hi _) ?_ ?_
  · intro T ht
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩
    · intro x hx
      have hk : p x ∈ K := mem_powerset.mp ht (mem_filter.mp hx).2
      by_contra hn
      exact mem_compl.mp hk (mem_image_of_mem p (mem_compl.mpr hn))
    · intro x y heq
      simp only [L,mem_filter,heq,mem_univ]
  · intro T ht
    obtain ⟨hT,hs⟩ := mem_filter.mp ht
    refine mem_powerset.mpr fun x hx => mem_compl.mpr ?_
    intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,hzy⟩ := mem_image.mp h
    exact mem_compl.mp hz (mem_powerset.mp hT ((hs z y hzy).mpr hy))
  · intro T ht
    ext x
    simp only [L,mem_filter,mem_univ,true_and]
    constructor
    · intro h
      obtain ⟨y,hy,heq⟩ := mem_image.mp h
      exact ((mem_filter.mp ht).2 y x heq).mp hy
    · exact mem_image_of_mem _
  · intros
    rw [hi]

end

section
variable {α V : Type*} [DecidableEq α] [DecidableEq V] [Fintype V]

omit [DecidableEq V] [Fintype V] in
lemma counted_quotient {β γ : Type*} (p : V → β) (g : V → γ)
    (S : Finset V) (h : ∀ x ∈ S, ∀ y ∈ S, p x = p y ↔ g x = g y) :
    (S.image p).card = (S.image g).card := by
  have hp : ∀ b ∈ S.image p, ∃ x ∈ S, p x = b := fun _ hb => mem_image.mp hb
  have hg : ∀ c ∈ S.image g, ∃ x ∈ S, g x = c := fun _ hc => mem_image.mp hc
  choose i hi he using hp
  choose j hj hf using hg
  refine card_bij' (fun b hb => g (i b hb)) (fun c hc => p (j c hc))
    (fun b hb => mem_image_of_mem _ (hi b hb))
    (fun c hc => mem_image_of_mem _ (hj c hc)) ?_ ?_
  · intro b hb
    exact ((h _ (hj _ _) _ (hi b hb)).mpr (hf _ _)).trans (he b hb)
  · intro c hc
    exact ((h _ (hi _ _) _ (hj c hc)).mp (he _ _)).trans (hf c hc)

omit [DecidableEq V] [Fintype V] in
lemma isolated_mark {A : Finset (Sym2 V)} {S : Finset V}
    (ha : ∀ x y, s(x,y) ∈ A → x ∈ S ∧ y ∈ S)
    {x y : V} (hx : x ∉ S) (h : CE x y A) : x = y := by
  have hh : (x = x) = (y = x) := walk_const (fun t => t = x) (by
    intro u v huv
    obtain ⟨hu,hv⟩ := ha _ _ huv
    exact propext (by grind)) h
  exact (hh.mp rfl).symm

lemma isolated_count {A : Finset (Sym2 V)} {S : Finset V}
    (ha : ∀ x y, s(x,y) ∈ A → x ∈ S ∧ y ∈ S) :
    (S.image (spanningGraph A).connectedComponentMk).card + Sᶜ.card = CC A := by
  let p := (spanningGraph A).connectedComponentMk
  have hi : Set.InjOn p (↑(Sᶜ) : Set V) := by
    intro x hx y _ hxy
    exact isolated_mark ha (mem_compl.mp hx) (SimpleGraph.ConnectedComponent.exact hxy)
  have hd : Disjoint (S.image p) (Sᶜ.image p) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
    obtain ⟨y,hy,hyx⟩ := mem_image.mp hz
    have := isolated_mark ha (mem_compl.mp hx) (SimpleGraph.ConnectedComponent.exact hyx.symm)
    exact mem_compl.mp hx (this ▸ hy)
  have hU : (univ.image p).card = CC A := by
    let : Fintype (spanningGraph A).ConnectedComponent := Fintype.ofFinite _
    rw [image_univ_of_surjective (components_onto A),card_univ]
    exact (Nat.card_eq_fintype_card).symm
  have hu : S ∪ Sᶜ = univ := by ext x; simp
  rw [← hU,← hu,image_union,card_union_of_disjoint hd,card_image_of_injOn hi]

omit [Fintype V] in
lemma side_reach {A B : Finset (Sym2 V)} {S : Finset V}
    (ha : ∀ x y, s(x,y) ∈ A → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x,y) ∈ B → x ∉ S ∧ y ∉ S)
    {x y : V} (hx : x ∈ S) (h : CE x y (A ∪ B)) :
    y ∈ S ∧ CE x y A := by
  let p := (spanningGraph A).connectedComponentMk
  let g := fun t => if t ∈ S then some (p t) else none
  have he : g x = g y := walk_const g (by
    intro u v huv
    rcases mem_union.mp huv with h' | h'
    · obtain ⟨hu,hv⟩ := ha _ _ h'
      simp only [g,if_pos hu,if_pos hv]
      exact congrArg some (SimpleGraph.ConnectedComponent.sound (mem_conn h'))
    · obtain ⟨hu,hv⟩ := hb _ _ h'
      simp only [g,if_neg hu,if_neg hv]) h
  by_cases hy : y ∈ S
  · simp only [g,if_pos hx,if_pos hy,Option.some.injEq] at he
    exact ⟨hy, SimpleGraph.ConnectedComponent.exact he⟩
  · simp only [g,if_pos hx,if_neg hy,reduceCtorEq] at he

omit [DecidableEq α] in
lemma local_endpoints (f : α → Sym2 V) {A E : Finset α} {S : Finset V}
    (h : A ⊆ E.filter (fun i => ∀ x ∈ f i, x ∈ S)) :
    ∀ x y, s(x,y) ∈ A.image f → x ∈ S ∧ y ∈ S := by
  intro x y he
  obtain ⟨i,hi,heq⟩ := mem_image.mp he
  have hc := (mem_filter.mp (h hi)).2
  rw [heq] at hc
  exact ⟨hc x (by simp),hc y (by simp)⟩

omit [DecidableEq α] in
lemma localized_disjoint (f : α → Sym2 V) (E : Finset α)
    {S T : Finset V} (hd : Disjoint S T) :
    Disjoint (E.filter fun i => ∀ x ∈ f i, x ∈ S) (E.filter fun i => ∀ x ∈ f i, x ∈ T) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨x,hx⟩ : ∃ x, x ∈ f i := by
    induction f i using Sym2.ind with
    | _ a b => exact ⟨a,by simp⟩
  exact Finset.disjoint_left.mp hd ((mem_filter.mp hi).2 x hx) ((mem_filter.mp hj).2 x hx)

lemma shore_count {A B : Finset (Sym2 V)} {S : Finset V}
    (ha : ∀ x y, s(x,y) ∈ A → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x,y) ∈ B → x ∉ S ∧ y ∉ S) :
    (S.image (spanningGraph (A ∪ B)).connectedComponentMk).card =
      CC A - Sᶜ.card := by
  have he : (S.image (spanningGraph (A ∪ B)).connectedComponentMk).card =
      (S.image (spanningGraph A).connectedComponentMk).card := by
    apply counted_quotient
    intro x hx y _
    rw [SimpleGraph.ConnectedComponent.eq,SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => (side_reach ha hb hx h).2, inc_conn subset_union_left⟩
  rw [he,← isolated_count ha]
  omega

lemma disjoint_count {S T : Finset V} (hd : Disjoint S T)
    {A B : Finset (Sym2 V)}
    (ha : ∀ x y, s(x,y) ∈ A → x ∈ S ∧ y ∈ S)
    (hb : ∀ x y, s(x,y) ∈ B → x ∈ T ∧ y ∈ T) :
    CC (A ∪ B) - (S ∪ T)ᶜ.card =
      CC A - Sᶜ.card + (CC B - Tᶜ.card) := by
  have ha' (x y) (h : s(x,y) ∈ A) : x ∉ T ∧ y ∉ T :=
    ⟨fun g => Finset.disjoint_left.mp hd (ha _ _ h).1 g,fun g => Finset.disjoint_left.mp hd (ha _ _ h).2 g⟩
  have hb' (x y) (h : s(x,y) ∈ B) : x ∉ S ∧ y ∉ S :=
    ⟨fun g => Finset.disjoint_left.mp hd g (hb _ _ h).1,fun g => Finset.disjoint_left.mp hd g (hb _ _ h).2⟩
  have hc : ∀ x y, s(x,y) ∈ A ∪ B → x ∈ S ∪ T ∧ y ∈ S ∪ T := by
    intro x y h
    rcases mem_union.mp h with h | h
    · exact ⟨mem_union_left _ (ha _ _ h).1,mem_union_left _ (ha _ _ h).2⟩
    · exact ⟨mem_union_right _ (hb _ _ h).1,mem_union_right _ (hb _ _ h).2⟩
  let p := (spanningGraph (A ∪ B)).connectedComponentMk
  have himg : Disjoint (S.image p) (T.image p) := by
    refine Finset.disjoint_left.mpr ?_
    intro z h h'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨y,hy,hyx⟩ := mem_image.mp h'
    exact Finset.disjoint_left.mp hd
      (side_reach ha hb' hx (SimpleGraph.ConnectedComponent.exact hyx.symm)).1 hy
  have h₀ := isolated_count hc
  rw [image_union,card_union_of_disjoint himg] at h₀
  have h₁ := shore_count hb ha'
  rw [union_comm B A] at h₁
  rw [← h₀,← shore_count ha hb',← h₁,Nat.add_sub_cancel]

lemma cut_localize (f : α → Sym2 V) (E : Finset α)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S))
    (S : Finset V) :
    let p := fun A : Finset α => (spanningGraph (A.image f)).connectedComponentMk
    (E.powerset.filter fun A => ∀ x y, p A x = p A y → (x ∈ S ↔ y ∈ S)) =
      (L S ∪ L Sᶜ).powerset := by
  intro p
  rw [hl,hl]
  ext A
  simp only [mem_filter,mem_powerset]
  constructor
  · rintro ⟨ha,h⟩ i hi
    have hc (x y) (hx : x ∈ f i) (hy : y ∈ f i) : x ∈ S ↔ y ∈ S := by
      have hh : CE x y (A.image f) := by
        have hmem := mem_image_of_mem f hi
        generalize f i = e at hmem hx hy
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Sym2.mem_iff] at hx hy
          rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
          · exact SimpleGraph.Reachable.rfl
          · exact mem_conn hmem
          · exact SimpleGraph.Reachable.symm (mem_conn hmem)
          · exact SimpleGraph.Reachable.rfl
      exact h x y (SimpleGraph.ConnectedComponent.sound hh)
    by_cases hw : ∀ x ∈ f i, x ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨ha hi,hw⟩)
    push Not at hw
    obtain ⟨x,hx,hn⟩ := hw
    exact mem_union_right _ (mem_filter.mpr ⟨ha hi,fun y hy =>
      mem_compl.mpr (fun hm => hn ((hc x y hx hy).mpr hm))⟩)
  · intro ha
    refine ⟨ha.trans (union_subset (filter_subset _ _) (filter_subset _ _)),?_⟩
    intro x y heq
    apply Iff.of_eq
    refine walk_const (A := A.image f) (fun u => u ∈ S) ?_
      (SimpleGraph.ConnectedComponent.exact heq)
    intro u v huv
    obtain ⟨i,hi,he⟩ := mem_image.mp huv
    rcases mem_union.mp (ha hi) with h | h <;> have hh := (mem_filter.mp h).2 <;> rw [he] at hh
    · exact propext ⟨fun _ => hh v (by simp),fun _ => hh u (by simp)⟩
    · have h₀ := mem_compl.mp (hh u (by simp))
      have h₁ := mem_compl.mp (hh v (by simp))
      exact propext (iff_of_false h₀ h₁)

lemma cut_sum (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S))
    (S : Finset V) (t : ℝ) :
    let p := fun A : Finset α => (spanningGraph (A.image f)).connectedComponentMk
    (∑ A ∈ E.powerset with (∀ x y, p A x = p A y → (x ∈ S ↔ y ∈ S)),
      t ^ (S.image (p A)).card * ∏ i ∈ A, z i) =
    (∏ i ∈ L Sᶜ, (1 + z i)) * ∑ A ∈ (L S).powerset,
      t ^ (CC (A.image f) - Sᶜ.card) * ∏ i ∈ A, z i := by
  intro p
  have hd : Disjoint (L S) (L Sᶜ) := by
    rw [hl,hl]
    exact localized_disjoint f E (Finset.disjoint_left.mpr fun _ h h' => mem_compl.mp h' h)
  have he := cut_localize f E L hl S
  dsimp only at he
  unfold p
  rw [he,separate_sum hd,prod_one_add,mul_comm,sum_mul_sum]
  refine sum_congr rfl fun A ha => sum_congr rfl fun B hb => ?_
  have h₀ := mem_powerset.mp ha
  have h₁ := mem_powerset.mp hb
  have hd' := Disjoint.mono h₀ h₁ hd
  rw [hl] at h₀ h₁
  have h₂ := local_endpoints f h₀
  have h₃ := local_endpoints f h₁
  have h₄ := shore_count (B := B.image f) h₂ (fun x y h =>
      ⟨mem_compl.mp (h₃ x y h).1,mem_compl.mp (h₃ x y h).2⟩)
  rw [image_union,h₄,prod_union hd',mul_assoc]

omit [DecidableEq α] in
lemma gas_scaling (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (hz : ∀ i ∈ E, 0 ≤ z i)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S)) :
    ∃ d : Finset V → ℝ, (∀ S, 0 ≤ d S) ∧
      (∀ S T, Disjoint S T → d (S ∪ T) = d S * d T) ∧
      ∀ S, (∏ i ∈ L Sᶜ, (1 + z i)) =
        (∏ i ∈ E, (1 + z i)) * d S * ∏ i ∈ L S, (1 + z i) := by
  have hedge : ∀ i, ∃ u v, f i = s(u,v) := by
    intro i
    induction f i using Sym2.ind with
    | _ u v => exact ⟨u,v,rfl⟩
  choose u v huv using hedge
  let g (S : Finset V) (i : α) (t : V) := if t ∈ S then (1 + z i)⁻¹ else (1 : ℝ)
  let d (S : Finset V) := ∏ i ∈ E, g S i (u i) * g S i (v i)
  refine ⟨d,?_,?_,?_⟩
  · intro S
    refine prod_nonneg fun i hi => ?_
    have h (a : V) : 0 ≤ g S i a := by
      unfold g
      split
      · exact inv_nonneg.mpr (add_nonneg zero_le_one (hz i hi))
      · exact zero_le_one
    exact mul_nonneg (h _) (h _)
  · intro S T hd
    unfold d
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have h (x : V) : g (S ∪ T) i x = g S i x * g T i x := by
      by_cases h : x ∈ S
      · have ht : x ∉ T := fun h' => Finset.disjoint_left.mp hd h h'
        simp [g,h,ht]
      · simp [g,h]
    rw [h,h]
    ring
  · intro S
    unfold d
    rw [hl,hl,prod_filter,prod_filter,← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have h : 1 + z i ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (hz i hi)).ne'
    have hlocal (T : Finset V) : (∀ x ∈ f i, x ∈ T) ↔ (u i ∈ T ∧ v i ∈ T) := by
      rw [huv]
      simp only [Sym2.mem_iff]
      constructor
      · exact fun g => ⟨g _ (Or.inl rfl),g _ (Or.inr rfl)⟩
      · rintro ⟨ha,hb⟩ x (rfl|rfl) <;> assumption
    simp only [hlocal]
    by_cases hu : u i ∈ S <;> by_cases hv : v i ∈ S <;>
      simp [g,hu,hv,h]

lemma gas_signs (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S))
    (d : Finset V → ℝ) (hd : ∀ S, 0 ≤ d S)
    (hm : ∀ S T, Disjoint S T → d (S ∪ T) = d S * d T) :
    let w := fun (S : Finset V) (D : Finset α) =>
      d S * ((∑ A ∈ D.powerset, (q-1) ^ (CC (A.image f) - Sᶜ.card) *
        ∏ i ∈ A, (1 + z i)) * ∏ i ∈ D, z i)
    (∀ S T, Disjoint S T → ∀ D ⊆ L S, ∀ J ⊆ L T,
      w (S ∪ T) (D ∪ J) = w S D * w T J) ∧
    ∀ a, ∀ S, a ∈ S → ∀ D ⊆ L S, (∀ y ∈ S, CE a y (D.image f)) → w S D ≤ 0 := by
  intro w
  constructor
  · intro S T hst D hD J hJ
    rw [hl] at hD hJ
    have hj := Disjoint.mono hD hJ (localized_disjoint f E hst)
    have h₀ :
        (∑ A ∈ (D ∪ J).powerset, (q-1) ^ (CC (A.image f) - (S ∪ T)ᶜ.card) *
            ∏ i ∈ A, (1 + z i)) =
          (∑ A ∈ D.powerset, (q-1) ^ (CC (A.image f) - Sᶜ.card) *
            ∏ i ∈ A, (1 + z i)) *
          ∑ A ∈ J.powerset, (q-1) ^ (CC (A.image f) - Tᶜ.card) *
            ∏ i ∈ A, (1 + z i) := by
      rw [separate_sum hj,sum_mul_sum]
      refine sum_congr rfl fun A ha => sum_congr rfl fun B hb => ?_
      have hs := (mem_powerset.mp ha).trans hD
      have ht := (mem_powerset.mp hb).trans hJ
      rw [image_union,disjoint_count hst (local_endpoints f hs) (local_endpoints f ht),
        pow_add,prod_union (Disjoint.mono (mem_powerset.mp ha) (mem_powerset.mp hb) hj)]
      ring
    unfold w
    rw [h₀,hm _ _ hst,prod_union hj]
    ring
  · intro a S ha D hD hc
    rw [hl] at hD
    have hde : D ⊆ E := hD.trans (filter_subset _ _)
    let p := (spanningGraph (D.image f)).connectedComponentMk
    have he : S.image p = {p a} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_image_of_mem _ ha))
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_singleton.mpr (SimpleGraph.ConnectedComponent.sound
        (SimpleGraph.Reachable.symm (hc x hx)))
    have hcnt := isolated_count (local_endpoints f hD)
    rw [he,card_singleton] at hcnt
    have hi := tutte_signed f D z q hq hq' (fun i h => hz i (hde h)) ∅ Sᶜ.card (by
      rw [empty_union]; omega)
    simp only [empty_union,show CC (D.image f) - Sᶜ.card = 1 by omega,
      pow_one,neg_one_mul,neg_nonneg] at hi
    exact mul_nonpos_of_nonneg_of_nonpos (hd S)
      (mul_nonpos_of_nonpos_of_nonneg hi (prod_nonneg fun i h => hz i (hde h)))

lemma gas_expansion (f : α → Sym2 V) (E : Finset α) (z : α → ℝ) (q : ℝ)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S))
    (d : Finset V → ℝ)
    (hd : ∀ S, (∏ i ∈ L Sᶜ, (1 + z i)) =
        (∏ i ∈ E, (1 + z i)) * d S * ∏ i ∈ L S, (1 + z i)) :
    let p := fun A : Finset α => (spanningGraph (A.image f)).connectedComponentMk
    let Z := fun U : Finset V => ∑ A ∈ E.powerset,
      q ^ (CC (A.image f) - (Uᶜ.image (p A)).card) * ∏ i ∈ A, z i
    let w := fun (S : Finset V) (D : Finset α) =>
      d S * ((∑ A ∈ D.powerset, (q-1) ^ (CC (A.image f) - Sᶜ.card) *
        ∏ i ∈ A, (1 + z i)) * ∏ i ∈ D, z i)
    ∀ U, Z U = (∏ i ∈ E, (1 + z i)) *
      ∑ S ∈ U.powerset, ∑ D ∈ (L S).powerset, w S D := by
  intro p Z w U
  have he (A : Finset α) : q ^ (CC (A.image f) - (Uᶜ.image (p A)).card) =
      ∑ S ∈ U.powerset with (∀ x y, p A x = p A y → (x ∈ S ↔ y ∈ S)),
        (q-1) ^ (S.image (p A)).card :=
    class_expansion (p A) (components_onto _) U q
  unfold Z
  simp only [he,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter]
  have h := cut_sum f E z L hl S (q-1)
  dsimp only at h
  unfold p w
  rw [h,hd,← mul_sum,inflate_sum]
  ring

lemma gas_fiber (f : α → Sym2 V) (E : Finset α)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S))
    {W T : Finset V} (ht : T ⊆ W) {a : V} (ha : a ∈ T) :
    ((L W).powerset.filter fun D => W.filter (fun y => CE a y (D.image f)) = T) =
      (L T ∪ L (W \ T)).powerset.filter (fun D => ∀ y ∈ T, CE a y (D.image f)) := by
  ext D
  simp only [mem_filter,mem_powerset]
  constructor
  · rintro ⟨hd,hc⟩
    have hm (x : V) : x ∈ T ↔ x ∈ W ∧ CE a x (D.image f) := by
      conv_lhs => rw [← hc]
      exact mem_filter
    refine ⟨?_,fun y hy => ((hm y).mp hy).2⟩
    intro i hi
    rw [hl,hl]
    rw [hl] at hd
    obtain ⟨he,h⟩ := mem_filter.mp (hd hi)
    have H (x y) (hx : x ∈ f i) (hy : y ∈ f i) : CE x y (D.image f) := by
      have hmem := mem_image_of_mem f hi
      generalize f i = e at hmem hx hy
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.mem_iff] at hx hy
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
        · exact SimpleGraph.Reachable.rfl
        · exact mem_conn hmem
        · exact SimpleGraph.Reachable.symm (mem_conn hmem)
        · exact SimpleGraph.Reachable.rfl
    by_cases hw : ∀ x ∈ f i, x ∈ T
    · exact mem_union_left _ (mem_filter.mpr ⟨he,hw⟩)
    push Not at hw
    obtain ⟨x,hx,hn⟩ := hw
    refine mem_union_right _ (mem_filter.mpr ⟨he,fun y hy => mem_sdiff.mpr ⟨h y hy,?_⟩⟩)
    intro hyt
    exact hn ((hm x).mpr ⟨h x hx,SimpleGraph.Reachable.trans ((hm y).mp hyt).2 (H _ _ hy hx)⟩)
  · rintro ⟨hd,hc⟩
    have hmono (S U : Finset V) (hs : S ⊆ U) : L S ⊆ L U := by
      rw [hl,hl]
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,fun v hv => hs ((mem_filter.mp hi).2 v hv)⟩
    refine ⟨hd.trans (union_subset (hmono _ _ ht) (hmono _ _ sdiff_subset)),?_⟩
    have hsub : W \ T ⊆ Tᶜ := fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
    have h₀ : D ∈ (L T ∪ L Tᶜ).powerset := mem_powerset.mpr (hd.trans
      (union_subset_union (Subset.refl _) (hmono _ _ hsub)))
    have hh := cut_localize f E L hl T
    dsimp only at hh
    rw [← hh] at h₀
    ext y
    rw [mem_filter]
    exact ⟨fun h => ((mem_filter.mp h₀).2 a y
        (SimpleGraph.ConnectedComponent.sound h.2)).mp ha,
      fun h => ⟨ht h,hc y h⟩⟩

lemma gas_collect (f : α → Sym2 V) (E : Finset α)
    (L : Finset V → Finset α)
    (hl : ∀ S, L S = E.filter (fun i => ∀ x ∈ f i, x ∈ S))
    (w : Finset V → Finset α → ℝ)
    (hw : (∀ S T, Disjoint S T → ∀ D ⊆ L S, ∀ J ⊆ L T,
      w (S ∪ T) (D ∪ J) = w S D * w T J) ∧
    ∀ a, ∀ S, a ∈ S → ∀ D ⊆ L S, (∀ y ∈ S, CE a y (D.image f)) → w S D ≤ 0) :
    let M := fun S => ∑ D ∈ (L S).powerset, w S D
    ∀ a, ∃ C : Finset V → ℝ, (∀ W, a ∈ W → C W ≤ 0) ∧
      ∀ W, a ∈ W → M W = ∑ T ∈ W.powerset with a ∈ T, C T * M (W \ T) := by
  intro M a
  let C := fun S => ∑ D ∈ (L S).powerset with (∀ y ∈ S, CE a y (D.image f)), w S D
  refine ⟨C,?_,?_⟩
  · intro W ha
    refine sum_nonpos fun D hd => ?_
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    exact hw.2 a W ha D (mem_powerset.mp hd) h
  intro W ha
  let g := fun D : Finset α => W.filter (fun y => CE a y (D.image f))
  have hg (D : Finset α) (_ : D ∈ (L W).powerset) :
      g D ∈ W.powerset.filter fun T => a ∈ T := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      mem_filter.mpr ⟨ha,SimpleGraph.Reachable.rfl⟩⟩
  unfold C M
  rw [← sum_fiberwise_of_maps_to hg]
  refine sum_congr rfl fun T ht => ?_
  obtain ⟨ht,hat⟩ := mem_filter.mp ht
  have ht' := mem_powerset.mp ht
  have hd : Disjoint T (W \ T) := disjoint_sdiff_self_right
  have hd' : Disjoint (L T) (L (W \ T)) := by
    rw [hl,hl]
    exact localized_disjoint f E hd
  unfold g
  rw [gas_fiber f E L hl ht' hat,sum_filter,separate_sum hd',sum_filter,sum_mul_sum]
  refine sum_congr rfl fun D hD => sum_congr rfl fun J hJ => ?_
  have h₀ := mem_powerset.mp hD
  have h₁ := mem_powerset.mp hJ
  have h₂ := hw.1 _ _ hd _ h₀ _ h₁
  rw [union_comm T,sdiff_union_of_subset ht'] at h₂
  rw [hl] at h₀ h₁
  have h₃ := local_endpoints f h₀
  have h₄ := local_endpoints f h₁
  have h₅ (x y) (h : s(x,y) ∈ J.image f) : x ∉ T ∧ y ∉ T :=
    ⟨(mem_sdiff.mp (h₄ x y h).1).2,(mem_sdiff.mp (h₄ x y h).2).2⟩
  have he : (∀ y ∈ T, CE a y (D.image f ∪ J.image f)) ↔
      (∀ y ∈ T, CE a y (D.image f)) :=
    ⟨fun h y hy => (side_reach h₃ h₅ hat (h y hy)).2,
      fun h y hy => inc_conn subset_union_left (h y hy)⟩
  rw [← image_union] at he
  rw [ite_mul,zero_mul]
  exact if_congr he h₂ rfl

/-- Wiring a larger set has diminishing returns. This finite proof of
the incident-edge inequality is inspired by the negative-activity
expansion of Bencs, Borbényi and Csikvári, arXiv:2612.19358, Section 4.
Each edge has its own weight. Repeated and degenerate labels are allowed. -/
lemma wiring_inequality (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ i ∈ E, 0 ≤ z i) :
    let p := fun A : Finset α => (spanningGraph (A.image f)).connectedComponentMk
    let Z := fun U : Finset V => ∑ A ∈ E.powerset,
      q ^ (CC (A.image f) - (Uᶜ.image (p A)).card) * ∏ i ∈ A, z i
    ∀ T, ∀ S ⊆ T, ∀ W ⊆ S, Z T * Z (S \ W) ≤ Z S * Z (T \ W) := by
  intro p Z
  let L := fun S : Finset V => E.filter (fun i => ∀ x ∈ f i, x ∈ S)
  obtain ⟨d,hd,hm,hw⟩ := gas_scaling f E z hz L (fun _ => rfl)
  let w := fun (S : Finset V) (D : Finset α) =>
    d S * ((∑ A ∈ D.powerset, (q-1) ^ (CC (A.image f) - Sᶜ.card) *
      ∏ i ∈ A, (1 + z i)) * ∏ i ∈ D, z i)
  let M := fun S => ∑ D ∈ (L S).powerset, w S D
  let F := fun S : Finset V => ∑ T ∈ S.powerset, M T
  let P := ∏ i ∈ E, (1 + z i)
  have he (S) : Z S = P * F S := gas_expansion f E z q L (fun _ => rfl) d hw S
  have hp : 0 < P := prod_pos fun i hi => add_pos_of_pos_of_nonneg zero_lt_one (hz i hi)
  have hf (S : Finset V) : 0 < F S := by
    apply pos_of_mul_pos_right _ hp.le
    rw [← he]
    unfold Z
    refine sum_pos' (fun A ha => mul_nonneg (pow_nonneg hq.le _) (prod_nonneg
      fun i hi => hz i (mem_powerset.mp ha hi))) ?_
    exact ⟨∅,mem_powerset.mpr (empty_subset _),mul_pos (pow_pos hq _) (by simp)⟩
  have hc := gas_convolution F M hf (fun _ => rfl) (gas_collect f E L (fun _ => rfl) w
    (gas_signs f E z q hq hq' hz L (fun _ => rfl) d hd hm))
  intro T S hs W hw'
  rw [he,he,he,he,mul_mul_mul_comm P (F T),mul_mul_mul_comm P (F S)]
  exact mul_le_mul_of_nonneg_left (hc T S hs W hw') (mul_nonneg hp.le hp.le)

omit [Fintype V] in
lemma star_reach (A : Finset (Sym2 V)) (a : V) (S : Finset V) (b : V) :
    let p := (spanningGraph A).connectedComponentMk
    CE a b (A ∪ S.image (fun v => s(a,v))) ↔ p b ∈ (insert a S).image p := by
  intro p
  let W := (insert a S).image p
  have ha : p a ∈ W := mem_image_of_mem _ (mem_insert_self _ _)
  constructor
  · intro h
    have hc : (p a ∈ W) = (p b ∈ W) := walk_const (fun t => p t ∈ W) (by
      intro u v huv
      rcases mem_union.mp huv with h' | h'
      · have he : p u = p v := SimpleGraph.ConnectedComponent.sound (mem_conn h')
        rw [he]
      obtain ⟨i,hi,he⟩ := mem_image.mp h'
      have hi' : p i ∈ W := mem_image_of_mem _ (mem_insert_of_mem hi)
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact propext (by tauto)) h
    exact hc.mp ha
  · intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    have h₀ : CE a i (A ∪ S.image (fun v => s(a,v))) := by
      rcases mem_insert.mp hi with rfl | hi
      · exact SimpleGraph.Reachable.rfl
      · exact mem_conn (mem_union_right _ (mem_image_of_mem (fun v => s(a,v)) hi))
    exact SimpleGraph.Reachable.trans h₀ (inc_conn subset_union_left
      (SimpleGraph.ConnectedComponent.exact he))

lemma star_count (A : Finset (Sym2 V)) (a : V) (S : Finset V) :
    let p := (spanningGraph A).connectedComponentMk
    CC (A ∪ S.image (fun v => s(a,v))) =
      CC A - ((insert a S).image p).card + 1 := by
  intro p
  have hb (T : Finset V) : (T.image p).card ≤ CC A := by
    let : Fintype (spanningGraph A).ConnectedComponent := Fintype.ofFinite _
    exact (card_le_univ _).trans_eq Nat.card_eq_fintype_card.symm
  induction S using Finset.induction_on with
  | empty =>
    have := hb {a}
    simp only [image_singleton,card_singleton] at this
    simp only [image_empty,union_empty,insert_empty_eq,image_singleton,card_singleton]
    omega
  | @insert b S _ ih =>
    rw [image_insert,union_insert,insert_comm a b,image_insert]
    have hi := count_insert (A ∪ S.image (fun v => s(a,v))) a b
    have he := star_reach A a S b
    by_cases h : p b ∈ (insert a S).image p
    · rw [if_pos (he.mpr h)] at hi
      rw [insert_eq_of_mem h]
      omega
    · rw [if_neg (fun hw => h (he.mp hw))] at hi
      rw [card_insert_of_notMem h]
      have h' := hb (insert b (insert a S))
      rw [image_insert,card_insert_of_notMem h] at h'
      omega

lemma wiring_arbitrary (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ i ∈ E, 0 ≤ z i) :
    let p := fun A : Finset α => (spanningGraph (A.image f)).connectedComponentMk
    let Z := fun U : Finset V => ∑ A ∈ E.powerset,
      q ^ (CC (A.image f) - (Uᶜ.image (p A)).card) * ∏ i ∈ A, z i
    ∀ T, ∀ S ⊆ T, ∀ W, Z T * Z (S \ W) ≤ Z S * Z (T \ W) := by
  intro p Z T S hs W
  have hm {A B : Finset V} (h : A ⊆ B) : Z B ≤ Z A := by
    refine sum_le_sum fun R hr => mul_le_mul_of_nonneg_right ?_
      (prod_nonneg fun i hi => hz i (mem_powerset.mp hr hi))
    have hi : Bᶜ ⊆ Aᶜ := fun x hx => mem_compl.mpr (fun ha => mem_compl.mp hx (h ha))
    have hc := card_le_card (image_subset_image (f := p R) hi)
    exact pow_le_pow_of_le_one hq.le hq' (by omega)
  have hh : Z T * Z (S \ (S ∩ W)) ≤ Z S * Z (T \ (S ∩ W)) :=
    wiring_inequality f E z q hq hq' hz T S hs _ inter_subset_left
  rw [show S \ (S ∩ W) = S \ W by ext x; simp only [mem_sdiff,mem_inter]; tauto] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (hm ?_) ?_)
  · intro x hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun h => (mem_sdiff.mp hx).2 (mem_inter.mp h).2⟩
  · exact sum_nonneg fun A ha => mul_nonneg (pow_nonneg hq.le _) (prod_nonneg
      fun i hi => hz i (mem_powerset.mp ha hi))

/-- The two edges being forced have one common endpoint. -/
lemma incident_force (f : α → Sym2 V) (E : Finset α) (z : α → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (a b c : V) :
    let Z := fun I : Finset (Sym2 V) => ∑ A ∈ E.powerset,
      q ^ CC (I ∪ A.image f) * ∏ i ∈ A, z i
    Z ∅ * Z {s(a,b),s(a,c)} ≤ Z {s(a,b)} * Z {s(a,c)} := by
  intro Z
  let p := fun A : Finset α => (spanningGraph (A.image f)).connectedComponentMk
  let F := fun U : Finset V => ∑ A ∈ E.powerset,
    q ^ (CC (A.image f) - (Uᶜ.image (p A)).card) * ∏ i ∈ A, z i
  have he (S : Finset V) :
      Z (S.image (fun v => s(a,v))) = q * F (insert a S)ᶜ := by
    unfold F Z
    rw [mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [union_comm,star_count,compl_compl,pow_succ]
    unfold p
    ring
  have ht : ({a,b} : Finset V)ᶜ ⊆ ({a} : Finset V)ᶜ := by
    intro x hx
    exact mem_compl.mpr fun h => mem_compl.mp hx (mem_insert.mpr (Or.inl (mem_singleton.mp h)))
  have h : F {a}ᶜ * F ({a,b}ᶜ \ {c}) ≤ F {a,b}ᶜ * F ({a}ᶜ \ {c}) :=
    wiring_arbitrary f E z q hq hq' hz _ _ ht {c}
  have hw (U : Finset V) : Uᶜ \ {c} = (insert c U)ᶜ := by
    ext x; simp only [mem_compl,mem_sdiff,mem_insert,mem_singleton]; tauto
  rw [hw,hw,insert_comm c a,Finset.pair_comm c b,Finset.pair_comm c a] at h
  have h₀ := he ∅
  have h₁ := he {b}
  have h₂ := he {c}
  have h₃ := he {b,c}
  simp only [image_empty,image_insert,image_singleton,insert_empty_eq] at h₀ h₁ h₂ h₃
  rw [h₀,h₁,h₂,h₃,mul_mul_mul_comm q (F {a}ᶜ),mul_mul_mul_comm q (F {a,b}ᶜ)]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg hq.le hq.le)

end

section
variable {V : Type*} [Finite V] [DecidableEq V]

lemma incident_background (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Finset (Sym2 V)) (a b u v : V) (hu : CE a u I) :
    let Z := fun I : Finset (Sym2 V) => ∑ A ∈ E.powerset,
      q ^ CC (I ∪ A) * ∏ i ∈ A, z i
    Z I * Z (insert s(a,b) (insert s(u,v) I)) ≤
      Z (insert s(a,b) I) * Z (insert s(u,v) I) := by
  intro Z
  obtain ⟨n,p,hp,hk⟩ := number_classes I
  let f := Sym2.map p
  let W := fun J : Finset (Sym2 (Fin n)) => ∑ A ∈ E.powerset,
      q ^ CC (J ∪ A.image f) * ∏ i ∈ A, z i
  have he (J : Finset (Sym2 V)) : Z (J ∪ I) = W (J.image f) := by
    refine sum_congr rfl fun A _ => ?_
    have h : CC (J ∪ I ∪ A) = CC (J.image f ∪ A.image f) := by
      rw [union_comm J I,union_assoc,← image_union]
      exact count_of_quot _ _ p hp (contract_event I _ p hp hk)
    rw [h]
  have h₀ := he ∅
  have h₁ := he {s(a,b)}
  have h₂ := he {s(u,v)}
  have h₃ := he {s(a,b),s(u,v)}
  have hpu := ((hk _ _).mpr hu).symm
  simp only [empty_union,image_empty,insert_union,singleton_union,image_insert,
    image_singleton,f,Sym2.map_mk,hpu] at h₀ h₁ h₂ h₃
  rw [h₀,h₁,h₂,h₃]
  exact incident_force f E z q hq hq' hz (p a) (p b) (p v)

lemma mass_wiring (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (I : Finset (Sym2 V)) (a b : V) :
    let Z := fun I : Finset (Sym2 V) => ∑ A ∈ E.powerset,
      q ^ CC (I ∪ A) * ∏ i ∈ A, z i
    let M := fun (I : Finset (Sym2 V)) (a b : V) => ∑ A ∈ E.powerset,
      if CE a b (I ∪ A) then q ^ CC (I ∪ A) * ∏ i ∈ A, z i else 0
    (1-q) * M I a b = Z I - q * Z (insert s(a,b) I) := by
  intro Z M
  unfold Z M
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  have h := count_insert (I ∪ A) a b
  rw [insert_union]
  by_cases hc : CE a b (I ∪ A)
  · rw [if_pos hc,add_zero] at h
    rw [if_pos hc,h]
    ring
  · rw [if_neg hc] at h
    rw [if_neg hc,← h,pow_succ]
    ring

/-- Forcing an edge at an endpoint of a query can only increase its
connection probability, even if an arbitrary set is already forced. -/
lemma incident_mono (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Finset (Sym2 V)) (a b u v : V) (hu : CE a u I) :
    let Z := fun I : Finset (Sym2 V) => ∑ A ∈ E.powerset,
      q ^ CC (I ∪ A) * ∏ i ∈ A, z i
    let M := fun (I : Finset (Sym2 V)) (a b : V) => ∑ A ∈ E.powerset,
      if CE a b (I ∪ A) then q ^ CC (I ∪ A) * ∏ i ∈ A, z i else 0
    M I a b * Z (insert s(u,v) I) ≤ M (insert s(u,v) I) a b * Z I := by
  intro Z M
  have h : Z I * Z (insert s(a,b) (insert s(u,v) I)) ≤
      Z (insert s(a,b) I) * Z (insert s(u,v) I) :=
    incident_background E z q hq hq'.le hz I a b u v hu
  have hm (J) : (1-q) * M J a b = Z J - q * Z (insert s(a,b) J) := mass_wiring E z q J a b
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hq')
  rw [← mul_assoc,← mul_assoc,hm,hm]
  linarith only [mul_le_mul_of_nonneg_left h hq.le]

lemma mix_aligned {x y w p X Y W P r : ℝ} (hp : 0 < p) (hP : 0 < P) (hr : 0 ≤ r)
    (h : x*y ≤ w*p) (H : X*Y ≤ W*P) (hx : x*P ≤ X*p) (hy : y*P ≤ Y*p) :
    (x + r*X) * (y + r*Y) ≤ (w + r*W) * (p + r*P) := by
  have hh : x*Y + X*y ≤ w*P + W*p := by
    apply le_of_mul_le_mul_left _ (mul_pos hp hP)
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_left h (sq_nonneg P),mul_le_mul_of_nonneg_left H (sq_nonneg p)]
  linarith only [h,mul_le_mul_of_nonneg_left hh hr,mul_le_mul_of_nonneg_left H (sq_nonneg r)]

lemma edge_peel (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Finset (Sym2 V)) (a b c d : V) (e : Sym2 V) (he : e ∉ E) (hw : 0 ≤ z e)
    (h₁ : ∃ u v, e = s(u,v) ∧ CE a u I)
    (h₂ : ∃ u v, e = s(u,v) ∧ CE c u I) :
    let μ := fun (H I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let M := fun (H I : Finset (Sym2 V)) (a b c d : V) =>
      μ H I (CE a b) * μ H I (CE c d) ≤
        μ H I (fun A => CE a b A ∧ CE c d A) * μ H I (fun _ => True)
    M E I a b c d → M E (insert e I) a b c d → M (insert e E) I a b c d := by
  intro μ M h₀ h
  have hi (X : Finset (Sym2 V) → Prop) :
      μ (insert e E) I X = μ E I X + z e * μ E (insert e I) X := by
    unfold μ
    rw [edge_sum_insert E z (fun A => if X (I ∪ A) then q ^ CC (I ∪ A) else 0) he]
    simp only [union_insert,insert_union]
  have hp (J : Finset (Sym2 V)) : 0 < μ E J (fun _ => True) := by
    unfold μ
    simp only [if_pos trivial]
    refine sum_pos' (fun A ha => mul_nonneg (pow_nonneg hq.le _) (prod_nonneg
      fun i hi => hz i (mem_powerset.mp ha hi))) ?_
    exact ⟨∅,mem_powerset.mpr (empty_subset _),mul_pos (pow_pos hq _) (by simp)⟩
  have hm (x y : V) (hx : ∃ u v, e = s(u,v) ∧ CE x u I) :
      μ E I (CE x y) * μ E (insert e I) (fun _ => True) ≤
        μ E (insert e I) (CE x y) * μ E I (fun _ => True) := by
    obtain ⟨u,v,rfl,hu⟩ := hx
    simpa only [μ,if_pos trivial,ite_mul,zero_mul] using incident_mono E z q hq hq' hz I x y u v hu
  unfold M
  simp only [hi]
  exact mix_aligned (hp _) (hp _) hw h₀ h (hm a b h₁) (hm c d h₂)

omit [Finite V] in
lemma no_exit (I E : Finset (Sym2 V)) (a : V)
    (hn : ¬ ∃ e ∈ E, ∃ u v, e = s(u,v) ∧ CE a u I)
    {A : Finset (Sym2 V)} (ha : A ⊆ E) {b : V}
    (h : CE a b (I ∪ A)) : CE a b I := by
  have he : CE a a I = CE a b I := walk_const (CE a · I)
    (by
      intro u v huv
      rcases mem_union.mp huv with hi | hw
      · have hv := mem_conn hi
        exact propext ⟨fun hu => SimpleGraph.Reachable.trans hu hv,fun hu =>
          SimpleGraph.Reachable.trans hu (SimpleGraph.Reachable.symm hv)⟩
      exact propext (iff_of_false (fun hu => hn ⟨_,ha hw,u,v,rfl,hu⟩)
          (fun hv => hn ⟨_,ha hw,v,u,Sym2.eq_swap,hv⟩))) h
  exact he.mp SimpleGraph.Reachable.rfl

/-- Two queried connections starting in the same fixed component
are positively correlated. There are no size or sparsity assumptions. -/
lemma common_terminal (E : Finset (Sym2 V)) (z : Sym2 V → ℝ)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Finset (Sym2 V)) (a b c d : V) (hac : CE a c I) :
    let μ := fun (H I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ H.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    let M := fun (H I : Finset (Sym2 V)) (a b c d : V) =>
      μ H I (CE a b) * μ H I (CE c d) ≤
        μ H I (fun A => CE a b A ∧ CE c d A) * μ H I (fun _ => True)
    M E I a b c d := by
  intro μ M
  induction E using Finset.strongInductionOn generalizing I with
  | _ E ih =>
    by_cases h : ∃ e ∈ E, ∃ u v, e = s(u,v) ∧ CE a u I
    · obtain ⟨e,he,u,v,heq,hu⟩ := h
      have hh := erase_ssubset he
      have hz' : ∀ i ∈ E.erase e, 0 ≤ z i := fun i h => hz i (hh.1 h)
      have hcu := SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hac) hu
      have hp := edge_peel (E.erase e) z q hq hq' hz' I a b c d e (notMem_erase _ _) (hz e he)
        ⟨u,v,heq,hu⟩ ⟨u,v,heq,hcu⟩ (ih _ hh hz' I hac)
        (ih _ hh hz' (insert e I) (inc_conn (subset_insert _ _) hac))
      rw [insert_erase he] at hp
      exact hp
    have hc (X : Finset (Sym2 V) → Prop) : μ E I (fun A => CE a b A ∧ X A) =
        if CE a b I then μ E I X else 0 := by
      by_cases hw : CE a b I
      · rw [if_pos hw]
        refine sum_congr rfl fun A _ => ?_
        simp only [inc_conn (subset_union_left (s₁ := I) (s₂ := A)) hw,true_and]
      rw [if_neg hw]
      refine sum_eq_zero fun A ha => ?_
      have hn : ¬ CE a b (I ∪ A) :=
        fun h' => hw (no_exit I E a h (mem_powerset.mp ha) h')
      simp only [hn,false_and,if_neg (not_false),zero_mul]
    have ht := hc (fun _ => True)
    simp only [and_true] at ht
    unfold M
    rw [ht,hc]
    split <;> simp [mul_comm]

end

section
variable {V : Type*} [Finite V] [DecidableEq V]

lemma pin_pos (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hz : ∀ i ∈ E, 0 ≤ z i) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    (∀ I, 0 < μ I (fun _ => True)) ∧ ∀ I P, 0 ≤ μ I P := by
  intro μ
  have hw (A) (ha : A ∈ E.powerset) : 0 ≤ ∏ i ∈ A, z i :=
    prod_nonneg (fun i hi => hz i (mem_powerset.mp ha hi))
  constructor
  · intro I
    simp only [μ,if_pos trivial]
    refine sum_pos' (fun A ha => mul_nonneg (pow_nonneg hq.le _) (hw A ha)) ?_
    exact ⟨∅,mem_powerset.mpr (empty_subset _),mul_pos (pow_pos hq _) (by simp)⟩
  · intro I P
    refine sum_nonneg fun A ha => mul_nonneg ?_ (hw A ha)
    split <;> first | exact pow_nonneg hq.le _ | exact le_rfl

lemma pin_diff (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    ∀ I (P Q : Finset (Sym2 V) → Prop), μ I (fun A => ¬ P A ∧ Q A) = μ I Q - μ I (fun A => P A ∧ Q A) := by
  intro μ I P Q
  unfold μ
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun A ha => ?_
  by_cases h : P (I ∪ A) <;> simp [h]

lemma pin_compl (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    ∀ I (P : Finset (Sym2 V) → Prop), μ I (fun A => ¬ P A) = μ I (fun _ => True) - μ I P := by
  intro μ I P
  unfold μ
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun A ha => ?_
  by_cases h : P (I ∪ A) <;> simp [h]

lemma pin_force (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ) (a b : V) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    ∀ I, q * μ (insert s(a,b) I) (fun _ => True) = q * μ I (fun _ => True) +
      (1-q) * μ I (fun A => ¬ CE a b A) := by
  intro μ I
  have h : (1-q)*μ I (CE a b) =
      μ I (fun _ => True) - q*μ (insert s(a,b) I) (fun _ => True) := by
    simpa only [μ,if_pos trivial,ite_mul,zero_mul] using mass_wiring E z q I a b
  rw [show μ I (fun A => ¬ CE a b A) =
      μ I (fun _ => True) - μ I (CE a b) from pin_compl E z q I _]
  linarith

lemma pin_mono (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i) (a b u v : V) (I : Finset (Sym2 V))
    (h : CE a u I) :
    let μ := fun (I : Finset (Sym2 V)) (X : Finset (Sym2 V) → Prop) =>
      ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i
    μ I (CE a b) * μ (insert s(u,v) I) (fun _ => True) ≤
      μ (insert s(u,v) I) (CE a b) * μ I (fun _ => True) := by
  intro μ
  simpa only [μ,if_pos trivial,ite_mul,zero_mul] using incident_mono E z q hq hq' hz I a b u v h


end
end RC.Hub.Base

/- ==== HubIncident ==== -/

/-!
A direct induction for the strengthened incident comparison used in
the four-arm certificate. The mathematical argument is Lijia Liu's
split-root argument (Corollaries 2–3 in the reports at Zenodo 25419275).
We retain a fixed background I and reuse @0thomas's pin_mono,
no_exit and mix_aligned from R2. No disjoint response sign is used.
-/

open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

private abbrev Ed (V : Type*) := Finset (Sym2 V)
private abbrev Event (V : Type*) := Ed V → Prop
variable {V : Type*} [Finite V] [DecidableEq V]

private def μ (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (I : Ed V) (X : Event V) : ℝ :=
  ∑ A ∈ E.powerset, (if X (I ∪ A) then q ^ CC (I ∪ A) else 0) * ∏ i ∈ A, z i

private def Z (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (I : Ed V) :=
  μ E z q I (fun _ => True)

lemma mass_insert (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (I : Ed V)
    (X : Event V) {e : Sym2 V} (he : e ∉ E) :
    μ (insert e E) z q I X = μ E z q I X + z e * μ E z q (insert e I) X := by
  unfold μ
  rw [edge_sum_insert E z (fun A => if X (I ∪ A) then q^CC (I ∪ A) else 0) he]
  simp only [union_insert,insert_union]

lemma tilt (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (I : Ed V) (a b : V) :
    q * Z E z q (insert s(a,b) I) = Z E z q I - (1-q)*μ E z q I (CE a b) := by
  have h : (1-q)*μ E z q I (CE a b) = Z E z q I - q * Z E z q (insert s(a,b) I) := by
    simpa only [μ,Z,if_true,ite_mul,zero_mul] using mass_wiring E z q I a b
  linarith only [h]

lemma lifted_ratio (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Ed V) (a b u v : V) (h : CE a u I) :
    μ E z q I (CE a b) * Z E z q (insert s(a,b) (insert s(u,v) I)) ≤
      μ E z q (insert s(u,v) I) (CE a b) * Z E z q (insert s(a,b) I) := by
  apply le_of_mul_le_mul_left _ hq
  rw [mul_left_comm,tilt,mul_left_comm q,tilt]
  have h' : μ E z q I (CE a b) * Z E z q (insert s(u,v) I) ≤
      μ E z q (insert s(u,v) I) (CE a b) * Z E z q I :=
    pin_mono E z q hq hq' hz a b u v I h
  linarith only [h']

/-- Conditioning on a successful ab gives at least the ac probability
obtained from wiring ab. This formulation involves no division. -/
theorem split_root (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i)
    (I : Ed V) (a b c : V) :
    μ E z q I (CE a b) * μ E z q (insert s(a,b) I) (CE a c) ≤
      μ E z q I (fun A => CE a b A ∧ CE a c A) * Z E z q (insert s(a,b) I) := by
  induction E using Finset.strongInductionOn generalizing I with
  | _ E ih =>
    by_cases h : ∃ e ∈ E, ∃ u v, e = s(u,v) ∧ CE a u I
    · obtain ⟨e,he,u,v,rfl,hu⟩ := h
      let e := s(u,v)
      let K := E.erase e
      have hk : K ⊂ E := erase_ssubset he
      have hz' : ∀ i ∈ K, 0 ≤ z i := fun i hi => hz i (hk.1 hi)
      have h₀ := ih K hk hz' I
      have h₁ := ih K hk hz' (insert e I)
      have hx := lifted_ratio K z q hq hq' hz' I a b u v hu
      have hy : μ K z q (insert s(a,b) I) (CE a c) * Z K z q (insert s(a,b) (insert e I)) ≤
          μ K z q (insert s(a,b) (insert e I)) (CE a c) * Z K z q (insert s(a,b) I) := by
        rw [insert_comm _ e I]
        exact pin_mono K z q hq hq' hz' a c u v (insert s(a,b) I)
          (inc_conn (subset_insert _ _) hu)
      have hp (J : Ed V) : 0 < Z K z q J := (pin_pos K z q hq hz').1 J
      have ht := mix_aligned (hp _) (hp _) (hz e he) h₀ h₁ hx hy
      have he' : e ∉ K := notMem_erase _ _
      rw [show E = insert e K from (insert_erase he).symm]
      simp only [Z,mass_insert K z q _ _ he',insert_comm e s(a,b) I]
      exact ht
    by_cases hc : CE a b I
    · have he : CC (insert s(a,b) I) = CC I := by
        simpa only [if_pos hc,add_zero] using count_insert I a b
      have heq (A : Ed V) : CC (insert s(a,b) I ∪ A) = CC (I ∪ A) := by
        rw [insert_union]
        exact redundant_insert _ subset_union_left he
      have eq (A : Ed V) : CE a c (insert s(a,b) I ∪ A) ↔ CE a c (I ∪ A) :=
        (eq_count_conn (union_subset_union (subset_insert _ _) (Subset.refl A))
          (heq A).symm a c).symm
      simp only [Z,μ,inc_conn (subset_union_left (s₁ := I) (s₂ := _)) hc,eq,heq,true_and]
      exact le_of_eq (mul_comm _ _)
    · have miss (A : Ed V) (hA : A ∈ E.powerset) : ¬ CE a b (I ∪ A) :=
        fun ht => hc (no_exit I E a h (mem_powerset.mp hA) ht)
      have hX : μ E z q I (CE a b) = 0 :=
        sum_eq_zero fun A hA => by rw [if_neg (miss _ hA),zero_mul]
      have hW : μ E z q I (fun A => CE a b A ∧ CE a c A) = 0 :=
        sum_eq_zero fun A hA => by simp only [miss _ hA,false_and,if_neg (not_false),zero_mul]
      rw [hX,hW,zero_mul,zero_mul]

end RC.Hub

/- ==== HubLaws ==== -/

/-!
Actual four-point tables and the two incident comparisons. The same
pinned sum is used throughout, including for coincident test endpoints.
-/
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

private def Law.Z (w : Law) := w.D + w.U + w.V + w.W
private def Law.X (w : Law) := w.U + w.W
private def Law.Y (w : Law) := w.V + w.W
private def Law.turn (w : Law) : Law := ⟨w.D,w.V,w.U,w.W,w.J⟩
private def Law.scale (r : ℝ) (w : Law) : Law :=
  ⟨r*w.D,r*w.U,r*w.V,r*w.W,r*w.J⟩
lemma Law.cov_eq (w : Law) : w.cov = w.W * w.Z - w.X*w.Y := by
  unfold cov Z X Y
  ring
lemma Law.snd_turn (w : Law) : w.sndLower = w.turn.fstLower := by
  simp only [turn,sndLower,fstLower,cov]
  ring
lemma Law.scale_cov (w : Law) (r : ℝ) : (w.scale r).cov = r^2*w.cov := by
  simp only [scale,cov]
  ring
lemma Law.scale_upper (w : Law) (r q : ℝ) : (w.scale r).upper q = r^2*w.upper q := by
  simp only [scale,upper,cov]
  ring
lemma Law.scale_fst (w : Law) (r : ℝ) : (w.scale r).fstLower = r^2*w.fstLower := by
  simp only [scale,fstLower,cov]
  ring
lemma Law.scale_snd (w : Law) (r : ℝ) : (w.scale r).sndLower = r^2*w.sndLower := by
  simp only [scale,sndLower,cov]
  ring

variable {V : Type*}

private def Jump (a b c d : V) (F : Ed V) : Prop :=
  ¬ CE c d F ∧ CE c d (insert s(a,b) F)

lemma jump_iff (a b c d : V) (F : Ed V) :
    Jump a b c d F ↔ ¬ CE c d F ∧
      (CE c a F ∧ CE d b F ∨ CE c b F ∧ CE d a F) := by
  unfold Jump
  rw [conn_add_edge]
  tauto

lemma jump_flip (a b c d : V) (F : Ed V) : Jump a b c d F ↔ Jump c d a b F := by
  have h (u v w x : V) : Jump u v w x F → Jump w x u v F := by
    rw [jump_iff,jump_iff]
    rintro ⟨h,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩
    · exact ⟨fun he => h (h₁.trans (he.trans h₂.symm)),Or.inl ⟨h₁.symm,h₂.symm⟩⟩
    · exact ⟨fun he => h (h₁.trans (he.symm.trans h₂.symm)),Or.inr ⟨h₂.symm,h₁.symm⟩⟩
  exact ⟨h a b c d,h c d a b⟩

variable [Finite V] [DecidableEq V] (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (I : Ed V) (a b c d : V)

private def readLaw : Law where
  D := μ E z q I (fun F => ¬CE a b F ∧ ¬CE c d F)
  U := μ E z q I (fun F => CE a b F ∧ ¬CE c d F)
  V := μ E z q I (fun F => ¬CE a b F ∧ CE c d F)
  W := μ E z q I (fun F => CE a b F ∧ CE c d F)
  J := μ E z q I (Jump a b c d)

lemma readLaw_X : (readLaw E z q I a b c d).X = μ E z q I (CE a b) := by
  simp only [Law.X,readLaw,μ,← sum_add_distrib]
  apply sum_congr rfl
  intro F _
  split_ifs <;> simp <;> tauto

lemma readLaw_Y : (readLaw E z q I a b c d).Y = μ E z q I (CE c d) := by
  simp only [Law.Y,readLaw,μ,← sum_add_distrib]
  apply sum_congr rfl
  intro F _
  split_ifs <;> simp <;> tauto

lemma readLaw_Z : (readLaw E z q I a b c d).Z = Z E z q I := by
  simp only [Law.Z,readLaw,Z,μ,← sum_add_distrib]
  apply sum_congr rfl
  intro F _
  by_cases h : CE a b (I ∪ F) <;> by_cases k : CE c d (I ∪ F) <;> simp [h,k]

lemma readLaw_turn : (readLaw E z q I a b c d).turn = readLaw E z q I c d a b := by
  have h : Jump a b c d = Jump c d a b := funext fun F => propext (jump_flip _ _ _ _ _)
  simp only [Law.turn,readLaw,h,and_comm]

lemma wire_hit :
    q * μ E z q (insert s(a,b) I) (CE c d) =
      μ E z q I (CE c d) + μ E z q I (Jump a b c d) -
        (1-q)*μ E z q I (fun F => CE a b F ∧ CE c d F) := by
  simp only [μ,mul_sum,← sum_add_distrib,← sum_sub_distrib,insert_union]
  refine sum_congr rfl fun F _ => ?_
  have ht := count_insert (I ∪ F) a b
  by_cases h : CE a b (I ∪ F)
  · rw [if_pos h,add_zero] at ht
    have hk := (eq_count_conn (subset_insert s(a,b) (I ∪ F)) ht.symm c d).symm
    have j : ¬ Jump a b c d (I ∪ F) := fun t => (jump_flip _ _ _ _ _ |>.mp t).1 h
    by_cases k : CE c d (I ∪ F) <;> simp [j,h,hk,ht,k]
    ring
  rw [if_neg h] at ht
  have jump : Jump a b c d (I ∪ F) ↔ ¬ CE c d (I ∪ F) ∧ CE c d (insert s(a,b) (I ∪ F)) := by
    rw [jump_iff,conn_add_edge];tauto
  simp only [jump,h,false_and,if_neg (not_false),← ht,pow_succ]
  by_cases k : CE c d (I ∪ F)
  · simp only [k,inc_conn (subset_insert s(a,b) (I ∪ F)) k,if_true,not_true,false_and,if_false]
    ring
  by_cases hv : CE c d (insert s(a,b) (I ∪ F)) <;> simp [k,hv]
  ring

lemma upper_identity :
    (readLaw E z q I a b c d).upper q =
      q * (μ E z q (insert s(a,b) I) (CE c d) * Z E z q I -
        μ E z q I (CE c d) * Z E z q (insert s(a,b) I)) := by
  let w := readLaw E z q I a b c d
  change w.J*w.Z - (1-q)*w.cov = _
  rw [w.cov_eq,show w.Z = _ from readLaw_Z E z q I a b c d,
    show w.X = _ from readLaw_X E z q I a b c d,
    show w.Y = _ from readLaw_Y E z q I a b c d,
    mul_sub q,← mul_assoc q,wire_hit,mul_left_comm q,tilt]
  dsimp only [w,readLaw]
  ring

lemma lower_identity :
    (readLaw E z q I a b c d).fstLower =
      q * (μ E z q I (fun F => CE a b F ∧ CE c d F) * Z E z q (insert s(a,b) I) -
        μ E z q I (CE a b) * μ E z q (insert s(a,b) I) (CE c d)) := by
  let w := readLaw E z q I a b c d
  change w.cov - (w.W + w.U)*w.J = _
  rw [add_comm w.W,w.cov_eq,
    show w.Z = _ from readLaw_Z E z q I a b c d,
    show w.U + w.W = _ from readLaw_X E z q I a b c d,
    show w.X = _ from readLaw_X E z q I a b c d,
    show w.Y = _ from readLaw_Y E z q I a b c d,
    mul_sub,mul_left_comm q,tilt,mul_left_comm q,wire_hit]
  dsimp only [w,readLaw]
  ring

theorem incident_bounds (hq : 0 < q) (hq' : q < 1) (hz : ∀ i ∈ E, 0 ≤ z i) :
    let w := readLaw E z q I a b a c
    0 ≤ w.upper q ∧ 0 ≤ w.fstLower ∧ 0 ≤ w.sndLower := by
  have lower (u v : V) : 0 ≤ (readLaw E z q I a u a v).fstLower := by
    rw [lower_identity]
    exact mul_nonneg hq.le (sub_nonneg.mpr (split_root E z q hq hq' hz I a u v))
  refine ⟨?_,lower _ _,?_⟩
  · rw [upper_identity]
    exact mul_nonneg hq.le (sub_nonneg.mpr (pin_mono E z q hq hq' hz a c a b I
      SimpleGraph.Reachable.rfl))
  · rw [Law.snd_turn,readLaw_turn]
    exact lower _ _

end RC.Hub

/- ==== HubPartition ==== -/

/-!
Represent a configuration by the partition induced on its four marks.
No enumeration of internal vertices or edges is needed.
-/
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

private abbrev Quad (V : Type*) := Fin 4 → V
private abbrev Labels := Quad ℕ

private def repr4 : ℕ → Labels
  | 0 => ![0,0,0,0]
  | 1 => ![0,0,0,1]
  | 2 => ![0,0,1,0]
  | 3 => ![0,0,1,1]
  | 4 => ![0,0,1,2]
  | 5 => ![0,1,0,0]
  | 6 => ![0,1,0,1]
  | 7 => ![0,1,0,2]
  | 8 => ![0,1,1,0]
  | 9 => ![0,1,1,1]
  | 10 => ![0,1,1,2]
  | 11 => ![0,1,2,0]
  | 12 => ![0,1,2,1]
  | 13 => ![0,1,2,2]
  | _ => ![0,1,2,3]

private def code {S : Type*} [DecidableEq S] (x : Quad S) : ℕ :=
  if x 0 = x 1 then
    if x 0 = x 2 then if x 0 = x 3 then 0 else 1
    else if x 0 = x 3 then 2 else if x 2 = x 3 then 3 else 4
  else if x 0 = x 2 then
    if x 0 = x 3 then 5 else if x 1 = x 3 then 6 else 7
  else if x 0 = x 3 then
    if x 1 = x 2 then 8 else 11
  else if x 1 = x 2 then
    if x 1 = x 3 then 9 else 10
  else if x 1 = x 3 then 12 else if x 2 = x 3 then 13 else 14

lemma code_lt {S : Type*} [DecidableEq S] (x : Quad S) : code x < 15 := by
  unfold code
  split_ifs <;> decide

set_option maxHeartbeats 1200000 in
lemma six_eq {S : Type*} [DecidableEq S] (x : Quad S) :
    let y := repr4 (code x)
    (x 0 = x 1 ↔ y 0 = y 1) ∧ (x 0 = x 2 ↔ y 0 = y 2) ∧
    (x 0 = x 3 ↔ y 0 = y 3) ∧ (x 1 = x 2 ↔ y 1 = y 2) ∧
    (x 1 = x 3 ↔ y 1 = y 3) ∧ (x 2 = x 3 ↔ y 2 = y 3) := by
  dsimp only [code]
  split_ifs <;> simp [repr4] <;> grind

lemma repr_eq {S : Type*} [DecidableEq S] (x : Quad S) (i j : Fin 4) :
    x i = x j ↔ repr4 (code x) i = repr4 (code x) j := by
  obtain ⟨a,b,c,d,e,f⟩ := six_eq x
  fin_cases i <;> fin_cases j <;>
    first | exact Iff.rfl | exact a | exact b | exact c | exact d | exact e | exact f |
      exact iff_of_true rfl rfl | exact eq_comm.trans (Iff.trans a eq_comm) |
      exact eq_comm.trans (Iff.trans b eq_comm) | exact eq_comm.trans (Iff.trans c eq_comm) |
      exact eq_comm.trans (Iff.trans d eq_comm) | exact eq_comm.trans (Iff.trans e eq_comm) |
      exact eq_comm.trans (Iff.trans f eq_comm)

lemma code_ext {S T : Type*} [DecidableEq S] [DecidableEq T] {x : Quad S} {y : Quad T}
    (h : ∀ i j, x i = x j ↔ y i = y j) : code x = code y := by
  simp only [code,h]

variable {V : Type*}

private def partition (a : Quad V) (A : Ed V) : ℕ :=
  code ((spanningGraph A).connectedComponentMk ∘ a)

lemma partition_lt (a : Quad V) (A : Ed V) : partition a A < 15 := code_lt _

lemma links (a : Quad V) (A : Ed V) (i j : Fin 4) :
    CE (a i) (a j) A ↔ repr4 (partition a A) i = repr4 (partition a A) j :=
  Iff.trans SimpleGraph.ConnectedComponent.eq.symm
    (repr_eq ((spanningGraph A).connectedComponentMk ∘ a) i j)

lemma regroup (a : Quad V) (A : Ed V) (g : Quad (Fin 4)) :
    partition (a ∘ g) A = code (repr4 (partition a A) ∘ g) := by
  apply code_ext
  intro i j
  exact repr_eq ((spanningGraph A).connectedComponentMk ∘ a) (g i) (g j)

private def sym : List (Quad (Fin 4)) :=
  [![0,1,2,3],
   ![0,1,3,2],
   ![1,0,2,3],
   ![1,0,3,2],
   ![2,3,0,1],
   ![2,3,1,0],
   ![3,2,0,1],
   ![3,2,1,0]]

private def safe (i : ℕ) := if i < 15 then i else 0

set_option maxHeartbeats 1200000 in
lemma orientation (p : List ℕ) (hp : p ∈ perms) :
    ∃ g ∈ sym, ∀ i : ℕ, i < 15 → ∀ j, i = safe (turn p j) ↔
      code (repr4 i ∘ g) = safe j := by
  have h : ∀ p ∈ perms, ∃ g ∈ sym, p.length = 15 ∧
      ∀ i ∈ List.range 15, ∀ j ∈ List.range 16,
        i = safe (turn p j) ↔ code (repr4 i ∘ g) = safe j := by
    decide +kernel
  obtain ⟨g,hg,hl,h⟩ := h p hp
  refine ⟨g,hg,fun i hi j => ?_⟩
  by_cases hj : j < 16
  · exact h i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)
  have ht : turn p j = turn p 15 := by
    unfold turn
    rw [List.getElem?_eq_none (by omega : p.length ≤ j),List.getElem?_eq_none hl.le]
  rw [ht,show safe j = safe 15 by unfold safe;split_ifs <;> omega]
  exact h i (List.mem_range.mpr hi) 15 (List.mem_range.mpr (by omega))

variable [Finite V]

private def masses (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) (i : ℕ) : ℝ :=
  ∑ A ∈ E.powerset, if partition a A = safe i then OMA.S_random_cluster_connectivity_positive_correlation.weight q z A else 0

lemma masses_rotate (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) (p : List ℕ)
    (hp : p ∈ perms) : ∃ g ∈ sym, permute p (masses E z q a) = masses E z q (a ∘ g) := by
  obtain ⟨g,hg,h⟩ := orientation p hp
  refine ⟨g,hg,?_⟩
  funext i
  refine sum_congr rfl fun A _ => ?_
  rw [regroup]
  exact if_congr (h _ (partition_lt a A) i) rfl rfl

lemma masses_nn (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hz : ∀ e ∈ E, 0 ≤ z e) (a : Quad V) (i : ℕ) : 0 ≤ masses E z q a i := by
  refine sum_nonneg fun A ha => ?_
  split
  · exact mul_nonneg (pow_nonneg hq.le _) (prod_nonneg fun e he => hz _ (mem_powerset.mp ha he))
  · exact le_rfl

lemma sep_positive (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hz : ∀ e ∈ E, 0 ≤ z e) (a : Quad V) (ha : Function.Injective a) :
    0 < masses E z q a 14 := by
  have he : partition a ∅ = 14 := by
    have h : partition a ∅ = code (id : Quad (Fin 4)) := by
      apply code_ext
      intro i j
      change (spanningGraph ∅).connectedComponentMk (a i) =
        (spanningGraph ∅).connectedComponentMk (a j) ↔ i = j
      rw [SimpleGraph.ConnectedComponent.eq]
      exact ⟨fun t => ha (walk_const id (by simp) t),fun hij => hij ▸ SimpleGraph.Reachable.rfl⟩
    rw [h];rfl
  apply sum_pos'
  · intro A hA
    split
    · exact mul_nonneg (pow_nonneg hq.le _) (prod_nonneg fun e hi => hz _ (mem_powerset.mp hA hi))
    · exact le_rfl
  · refine ⟨∅,mem_powerset.mpr (empty_subset _),?_⟩
    rw [if_pos (show partition a ∅ = safe 14 from he)]
    exact mul_pos (pow_pos hq _) (by simp)

end RC.Hub

/- ==== HubWire ==== -/

/-! Exhaustive wiring on four terminal labels and the partition-sum identity
that justifies the 15-state calculation on an arbitrary finite graph. -/

open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

private abbrev Wire := Fin 4 × Fin 4
private abbrev Wires := List Wire
private def merge (x : Labels) (e : Wire) : Labels :=
  fun i => if x i = x e.1 then x e.2 else x i

private def route (x : Labels) : Wires → ℕ × Labels
  | [] => (0,x)
  | e::L =>
    let a := route x L
    (a.1 + (if a.2 e.1 = a.2 e.2 then 1 else 0),merge a.2 e)

variable {V : Type*} [DecidableEq V]

private def pins (a : Quad V) : Wires → Ed V
  | [] => ∅
  | e::L => insert s(a e.1,a e.2) (pins a L)

lemma merge_ok (a : Quad V) (F : Ed V) (x : Labels)
    (h : ∀ i j, CE (a i) (a j) F ↔ x i = x j) (e : Wire) :
    ∀ i j, CE (a i) (a j) (insert s(a e.1,a e.2) F) ↔ merge x e i = merge x e j := by
  intro i j
  simp only [conn_add_edge,h,merge]
  split_ifs <;> grind

variable [Finite V]

theorem route_ok (a : Quad V) (A : Ed V) (L : Wires) :
    let m := route (repr4 (partition a A)) L
    CC (pins a L ∪ A) + L.length = CC A + m.1 ∧
      ∀ i j, CE (a i) (a j) (pins a L ∪ A) ↔ m.2 i = m.2 j := by
  induction L with
  | nil =>
    simp only [route,pins,empty_union,List.length_nil,add_zero,true_and]
    exact links a A
  | cons e L ih =>
    obtain ⟨hk,he⟩ := ih
    simp only [route,pins,insert_union,List.length_cons]
    refine ⟨?_,merge_ok _ _ _ he e⟩
    have ht := count_insert (pins a L ∪ A) (a e.1) (a e.2)
    simp only [he] at ht
    split at ht <;> rename_i hh <;> simp [hh] <;> omega

private def indicator (q : ℝ) (z : ℕ → ℝ) (L : Wires) (P : Labels → Bool) : ℝ :=
  ∑ i ∈ range 15, let v := route (repr4 i) L
    if P v.2 then q^v.1 * z i else 0

omit [DecidableEq V] in
lemma range_of_mass (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (I : ℕ → ℝ) :
    (∑ i ∈ range 15, I i * masses E z q a i) =
      ∑ A ∈ E.powerset, I (partition a A) *
        OMA.S_random_cluster_connectivity_positive_correlation.weight q z A := by
  simp only [masses,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  have hi : partition a A ∈ range 15 := mem_range.mpr (partition_lt a A)
  rw [sum_congr (s₂ := range 15) (g := fun i =>
    if partition a A = i then I i * OMA.S_random_cluster_connectivity_positive_correlation.weight q z A
    else 0) rfl (by
      intro i hh
      simp only [safe,if_pos (mem_range.mp hh),mul_ite,mul_zero])]
  rw [sum_ite_eq,if_pos hi]

lemma pin_read (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (L : Wires) (X : Event V) (P : Labels → Bool)
    (h : ∀ A x, (∀ i j, CE (a i) (a j) A ↔ x i = x j) → (X A ↔ P x)) :
    q^L.length * μ E z q (pins a L) X = indicator q (masses E z q a) L P := by
  let I (i : ℕ) := let r := route (repr4 i) L
                  if P r.2 then q^r.1 else 0
  have hv : indicator q (masses E z q a) L P =
      ∑ i ∈ range 15, I i * masses E z q a i := by
    refine sum_congr rfl fun i _ => ?_
    simp only [I,ite_mul,zero_mul]
  rw [hv,range_of_mass,μ,mul_sum]
  refine sum_congr rfl fun A _ => ?_
  obtain ⟨hk,he⟩ := route_ok a A L
  have hx := h _ _ he
  dsimp only [I,OMA.S_random_cluster_connectivity_positive_correlation.weight]
  by_cases hX : X (pins a L ∪ A)
  · rw [if_pos hX,if_pos (hx.mp hX)]
    rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add]
    congr 2
    omega
  rw [if_neg hX,if_neg (mt hx.mpr hX)]
  simp

private def profile (q : ℝ) (z : ℕ → ℝ) (L : Wires) (i j k l : Fin 4) : Law :=
  let h := indicator q z L
  ⟨h (fun x => decide (x i ≠ x j ∧ x k ≠ x l)),
   h (fun x => decide (x i = x j ∧ x k ≠ x l)),
   h (fun x => decide (x i ≠ x j ∧ x k = x l)),
   h (fun x => decide (x i = x j ∧ x k = x l)),
   h (fun x => decide (x k ≠ x l ∧ (x k = x i ∧ x l = x j ∨ x k = x j ∧ x l = x i)))⟩

lemma law_ext {w v : Law} (h₀ : w.D = v.D) (h₁ : w.U = v.U) (h₂ : w.V = v.V)
    (h₃ : w.W = v.W) (h₄ : w.J = v.J) : w = v := by
  cases w; cases v; congr

theorem profile_law (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (L : Wires) (i j k l : Fin 4) :
    (readLaw E z q (pins a L) (a i) (a j) (a k) (a l)).scale (q^L.length) =
      profile q (masses E z q a) L i j k l := by
  apply law_ext
  all_goals
    simp only [Law.scale,readLaw,profile]
    apply pin_read
    intro A x h
  · simp only [h,decide_eq_true_eq]
  · simp only [h,decide_eq_true_eq]
  · simp only [h,decide_eq_true_eq]
  · simp only [h,decide_eq_true_eq]
  · simp only [jump_iff,h,decide_eq_true_eq]

theorem adjacent_profile (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E, 0 ≤ z e) (a : Quad V)
    (L : Wires) (i j k : Fin 4) :
    let w := profile q (masses E z q a) L i j i k
    0 ≤ w.upper q ∧ 0 ≤ w.fstLower ∧ 0 ≤ w.sndLower := by
  rw [← profile_law]
  obtain ⟨h₁,h₂,h₃⟩ := incident_bounds E z q (pins a L) (a i) (a j) (a k) hq hq' hz
  simp only [Law.scale_upper,Law.scale_fst,Law.scale_snd]
  exact ⟨mul_nonneg (sq_nonneg _) h₁,mul_nonneg (sq_nonneg _) h₂,mul_nonneg (sq_nonneg _) h₃⟩

end RC.Hub

/- ==== HubRows ==== -/

/-! Explicit coarsenings of the fifteen partition masses. Every row is
checked against the generic wiring operation on a component labeling. -/
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

lemma fifteen (h : ℕ → ℝ) :
    (∑ i ∈ range 15, h i) = 0 + h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 + h 10 + h 11 + h 12 + h 13 + h 14 := by
  norm_num [sum_range_succ]


set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
lemma row_w00 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [] 0 1 2 3 = w00 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w00]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 6 + q^0 * z 7 + q^0 * z 8 + 0 + q^0 * z 10 + q^0 * z 11 + q^0 * z 12 + 0 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w00]
    change 0 + 0 + q^0 * z 1 + q^0 * z 2 + 0 + q^0 * z 4 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w00]
    change 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 5 + 0 + 0 + 0 + q^0 * z 9 + 0 + 0 + 0 + q^0 * z 13 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w00]
    change 0 + q^0 * z 0 + 0 + 0 + q^0 * z 3 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w00]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 6 + 0 + q^0 * z 8 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
lemma row_w03 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(0,1)] 0 1 2 3 = w03 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w03]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w03]
    change 0 + 0 + q^1 * z 1 + q^1 * z 2 + 0 + q^1 * z 4 + 0 + 0 + q^0 * z 7 + 0 + 0 + q^0 * z 10 + q^0 * z 11 + q^0 * z 12 + 0 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w03]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w03]
    change 0 + q^1 * z 0 + 0 + 0 + q^1 * z 3 + 0 + q^0 * z 5 + q^0 * z 6 + 0 + q^0 * z 8 + q^0 * z 9 + 0 + 0 + 0 + q^0 * z 13 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w03]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
lemma row_w05 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(0,2)] 0 1 2 3 = w05 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w05]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 6 + q^1 * z 7 + 0 + 0 + 0 + 0 + q^0 * z 12 + 0 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w05]
    change 0 + 0 + q^1 * z 1 + 0 + 0 + q^0 * z 4 + 0 + 0 + 0 + 0 + 0 + q^0 * z 10 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w05]
    change 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 5 + 0 + 0 + 0 + 0 + 0 + q^0 * z 11 + 0 + q^0 * z 13 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w05]
    change 0 + q^1 * z 0 + 0 + q^0 * z 2 + q^0 * z 3 + 0 + 0 + 0 + 0 + q^0 * z 8 + q^0 * z 9 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w05]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 6 + 0 + 0 + 0 + 0 + 0 + q^0 * z 12 + 0 + 0 = _
    ring

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
lemma row_w06 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(1,2)] 0 1 2 3 = w06 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w06]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 8 + 0 + q^1 * z 10 + q^0 * z 11 + 0 + 0 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w06]
    change 0 + 0 + q^1 * z 1 + 0 + 0 + q^0 * z 4 + 0 + 0 + q^0 * z 7 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w06]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 9 + 0 + 0 + q^0 * z 12 + q^0 * z 13 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w06]
    change 0 + q^1 * z 0 + 0 + q^0 * z 2 + q^0 * z 3 + 0 + q^0 * z 5 + q^0 * z 6 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w06]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 8 + 0 + 0 + q^0 * z 11 + 0 + 0 + 0 = _
    ring

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
lemma row_w07 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(0,1),(0,2)] 0 1 2 3 = w07 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w07]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w07]
    change 0 + 0 + q^2 * z 1 + 0 + 0 + q^1 * z 4 + 0 + 0 + q^1 * z 7 + 0 + 0 + q^1 * z 10 + 0 + 0 + 0 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w07]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w07]
    change 0 + q^2 * z 0 + 0 + q^1 * z 2 + q^1 * z 3 + 0 + q^1 * z 5 + q^1 * z 6 + 0 + q^1 * z 8 + q^1 * z 9 + 0 + q^0 * z 11 + q^0 * z 12 + q^0 * z 13 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w07]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
lemma row_w09 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(0,3)] 0 1 2 3 = w09 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w09]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 8 + 0 + q^0 * z 10 + q^1 * z 11 + 0 + 0 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w09]
    change 0 + 0 + 0 + q^1 * z 2 + 0 + q^0 * z 4 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 12 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w09]
    change 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 5 + 0 + q^0 * z 7 + 0 + 0 + 0 + 0 + 0 + q^0 * z 13 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w09]
    change 0 + q^1 * z 0 + q^0 * z 1 + 0 + q^0 * z 3 + 0 + 0 + q^0 * z 6 + 0 + 0 + q^0 * z 9 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w09]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 8 + 0 + q^0 * z 10 + 0 + 0 + 0 + 0 = _
    ring

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
lemma row_w10 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(1,3)] 0 1 2 3 = w10 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w10]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 6 + q^0 * z 7 + 0 + 0 + 0 + 0 + q^1 * z 12 + 0 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w10]
    change 0 + 0 + 0 + q^1 * z 2 + 0 + q^0 * z 4 + 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 11 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w10]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 9 + q^0 * z 10 + 0 + 0 + q^0 * z 13 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w10]
    change 0 + q^1 * z 0 + q^0 * z 1 + 0 + q^0 * z 3 + 0 + q^0 * z 5 + 0 + 0 + q^0 * z 8 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w10]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 6 + q^0 * z 7 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
lemma row_w11 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(0,1),(0,3)] 0 1 2 3 = w11 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w11]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w11]
    change 0 + 0 + 0 + q^2 * z 2 + 0 + q^1 * z 4 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 11 + q^1 * z 12 + 0 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w11]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w11]
    change 0 + q^2 * z 0 + q^1 * z 1 + 0 + q^1 * z 3 + 0 + q^1 * z 5 + q^1 * z 6 + q^0 * z 7 + q^1 * z 8 + q^1 * z 9 + q^0 * z 10 + 0 + 0 + q^0 * z 13 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w11]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
lemma row_w12 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(2,3)] 0 1 2 3 = w12 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w12]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w12]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w12]
    change 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 5 + 0 + q^0 * z 7 + 0 + q^1 * z 9 + q^0 * z 10 + q^0 * z 11 + q^0 * z 12 + q^1 * z 13 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w12]
    change 0 + q^1 * z 0 + q^0 * z 1 + q^0 * z 2 + q^1 * z 3 + q^0 * z 4 + 0 + q^0 * z 6 + 0 + q^0 * z 8 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w12]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
lemma row_w13 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(0,2),(0,3)] 0 1 2 3 = w13 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w13]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w13]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w13]
    change 0 + 0 + 0 + 0 + 0 + 0 + q^2 * z 5 + 0 + q^1 * z 7 + 0 + 0 + 0 + q^1 * z 11 + 0 + q^1 * z 13 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w13]
    change 0 + q^2 * z 0 + q^1 * z 1 + q^1 * z 2 + q^1 * z 3 + q^0 * z 4 + 0 + q^1 * z 6 + 0 + q^1 * z 8 + q^1 * z 9 + q^0 * z 10 + 0 + q^0 * z 12 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w13]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
lemma row_w14 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(1,2),(1,3)] 0 1 2 3 = w14 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w14]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w14]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w14]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^2 * z 9 + q^1 * z 10 + 0 + q^1 * z 12 + q^1 * z 13 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w14]
    change 0 + q^2 * z 0 + q^1 * z 1 + q^1 * z 2 + q^1 * z 3 + q^0 * z 4 + q^1 * z 5 + q^1 * z 6 + q^0 * z 7 + q^1 * z 8 + 0 + 0 + q^0 * z 11 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w14]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
lemma row_w15 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(0,1),(0,2),(0,3)] 0 1 2 3 = w15 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,w15]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w15]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w15]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,w15]
    change 0 + q^3 * z 0 + q^2 * z 1 + q^2 * z 2 + q^2 * z 3 + q^1 * z 4 + q^2 * z 5 + q^2 * z 6 + q^1 * z 7 + q^2 * z 8 + q^2 * z 9 + q^1 * z 10 + q^1 * z 11 + q^1 * z 12 + q^1 * z 13 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,w15]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
lemma row_x0 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [] 0 1 0 2 = x0 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,x0]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 8 + q^0 * z 9 + q^0 * z 10 + q^0 * z 11 + q^0 * z 12 + q^0 * z 13 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,x0]
    change 0 + 0 + 0 + q^0 * z 2 + q^0 * z 3 + q^0 * z 4 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x0]
    change 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 5 + q^0 * z 6 + q^0 * z 7 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x0]
    change 0 + q^0 * z 0 + q^0 * z 1 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x0]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 8 + q^0 * z 9 + q^0 * z 10 + 0 + 0 + 0 + 0 = _
    ring

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
lemma row_x03 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(0,3)] 0 1 0 2 = x03 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,x03]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 8 + 0 + q^0 * z 10 + q^1 * z 11 + 0 + 0 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,x03]
    change 0 + 0 + 0 + q^1 * z 2 + 0 + q^0 * z 4 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 12 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x03]
    change 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 5 + 0 + q^0 * z 7 + 0 + 0 + 0 + 0 + 0 + q^0 * z 13 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x03]
    change 0 + q^1 * z 0 + q^0 * z 1 + 0 + q^0 * z 3 + 0 + 0 + q^0 * z 6 + 0 + 0 + q^0 * z 9 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x03]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 8 + 0 + q^0 * z 10 + 0 + 0 + 0 + 0 = _
    ring

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
lemma row_x13 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(1,3)] 0 1 0 2 = x13 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,x13]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 9 + q^0 * z 10 + 0 + q^1 * z 12 + q^0 * z 13 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,x13]
    change 0 + 0 + 0 + q^1 * z 2 + 0 + q^0 * z 4 + 0 + 0 + 0 + 0 + 0 + 0 + q^0 * z 11 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x13]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 6 + q^0 * z 7 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x13]
    change 0 + q^1 * z 0 + q^0 * z 1 + 0 + q^0 * z 3 + 0 + q^0 * z 5 + 0 + 0 + q^0 * z 8 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x13]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 9 + q^0 * z 10 + 0 + 0 + q^0 * z 13 + 0 = _
    ring

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
lemma row_x23 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [(2,3)] 0 1 0 2 = x23 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,x23]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 9 + q^0 * z 10 + 0 + q^0 * z 12 + q^1 * z 13 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,x23]
    change 0 + 0 + 0 + 0 + q^1 * z 3 + q^0 * z 4 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x23]
    change 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 5 + 0 + q^0 * z 7 + 0 + 0 + 0 + q^0 * z 11 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x23]
    change 0 + q^1 * z 0 + q^0 * z 1 + q^0 * z 2 + 0 + 0 + 0 + q^0 * z 6 + 0 + q^0 * z 8 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,x23]
    change 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + q^1 * z 9 + q^0 * z 10 + 0 + q^0 * z 12 + 0 + 0 = _
    ring

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
lemma row_y0 (q : ℝ) (z : ℕ → ℝ) :
    profile q z [] 0 2 0 3 = y0 q z := by
  apply law_ext
  · simp only [profile,indicator,fifteen,y0]
    change 0 + 0 + 0 + 0 + q^0 * z 3 + q^0 * z 4 + 0 + 0 + 0 + 0 + q^0 * z 9 + q^0 * z 10 + 0 + q^0 * z 12 + q^0 * z 13 + q^0 * z 14 = _
    ring
  · simp only [profile,indicator,fifteen,y0]
    change 0 + 0 + q^0 * z 1 + 0 + 0 + 0 + 0 + q^0 * z 6 + q^0 * z 7 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,y0]
    change 0 + 0 + 0 + q^0 * z 2 + 0 + 0 + 0 + 0 + 0 + q^0 * z 8 + 0 + 0 + q^0 * z 11 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,y0]
    change 0 + q^0 * z 0 + 0 + 0 + 0 + 0 + q^0 * z 5 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = _
    ring
  · simp only [profile,indicator,fifteen,y0]
    change 0 + 0 + 0 + 0 + q^0 * z 3 + 0 + 0 + 0 + 0 + 0 + q^0 * z 9 + 0 + 0 + 0 + q^0 * z 13 + 0 = _
    ring

end RC.Hub

/- ==== HubGraph ==== -/

/-! From actual graph masses to the squarefree four-arm term.
Only the old sign for the same two tests is required. -/

open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

set_option maxHeartbeats 1500000 in
lemma old_symmetry (q : ℝ) (z : ℕ → ℝ) (p : List ℕ) (hp : p ∈ perms) :
    (w00 q (permute p z)).cov = (w00 q z).cov := by
  simp only [perms,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [w00,Law.cov,permute,turn] <;> ring

variable {V : Type*}

theorem graph_admissible [Finite V] (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ E, 0 ≤ z e) (a : Quad V)
    (h : 0 ≤ (w00 q (masses E z q a)).cov) :
    ∀ p ∈ perms, Admissible q (permute p (masses E z q a)) := by
  intro p hp
  have hh : 0 ≤ (w00 q (permute p (masses E z q a))).cov := by rwa [old_symmetry _ _ _ hp]
  obtain ⟨g,_,hmg⟩ := masses_rotate E z q a p hp
  rw [hmg] at hh ⊢
  have H := adjacent_profile E z q hq hq' hz (a ∘ g)
  have u := H [(0,3)] 0 1 2
  have v := H [(1,3)] 0 1 2
  have w := H [(2,3)] 0 1 2
  have x := H [] 0 1 2
  have y := H [] 0 2 3
  rw [row_x03] at u
  rw [row_x13] at v
  rw [row_x23] at w
  rw [row_x0] at x
  rw [row_y0] at y
  exact ⟨u.1,u.2.1,v.2.2,w.1,w.2.1,x.1,x.2.1,x.2.2,hh,y.1⟩

section Graph
variable [Fintype V] (G : SimpleGraph V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)

lemma empty_read (X : Event V) : μ G.edgeFinset z q ∅ X = partitionSum G q z X := by
  simp only [μ,empty_union,partitionSum,sum_filter,ite_mul,zero_mul,
    OMA.S_random_cluster_connectivity_positive_correlation.weight]

theorem old_sign :
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3) ↔
      0 ≤ (w00 q (masses G.edgeFinset z q a)).cov := by
  rw [← row_w00,← profile_law,Law.scale_cov]
  simp only [List.length_nil,pow_zero,one_pow,one_mul,pins]
  rw [Law.cov_eq,readLaw_X,readLaw_Y,readLaw_Z,sub_nonneg]
  simp only [readLaw,Z,empty_read,CorrelationInequality]

end Graph
end RC.Hub

/- ==== HubMix ==== -/

/-! Real and mixed link comparisons following Lijia Liu, Connectivity
below one: an extremal sign rule and the four-arm obstruction, §§4–5,
https://zenodo.org/records/25419275. All formulas use unnormalized masses. -/

open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

namespace Law

private def dx (x y : Law) := x.Z*y.X - x.X*y.Z
private def dy (x y : Law) := x.Z*y.Y - x.Y*y.Z

lemma polarization (x y : Law) :
    phi x y * x.Z * y.Z =
      x.cov*y.Z^2 + y.cov*x.Z^2 + dx x y * dy x y := by
  unfold phi cov dx dy X Y Z
  ring

lemma aligned {x y : Law} (hx : 0 < x.Z) (hy : 0 < y.Z)
    (hc : 0 ≤ x.cov) (hd : 0 ≤ y.cov) (he : 0 ≤ dx x y) (hf : 0 ≤ dy x y) :
    0 ≤ phi x y := by
  apply nonneg_of_mul_nonneg_left _ (mul_pos hx hy)
  rw [← mul_assoc,polarization]
  exact add_nonneg (add_nonneg (mul_nonneg hc (sq_nonneg _))
    (mul_nonneg hd (sq_nonneg _))) (mul_nonneg he hf)

lemma trans_dx {x y z : Law} (hx : 0 < x.Z) (hy : 0 < y.Z) (hz : 0 < z.Z)
    (h₁ : 0 ≤ dx x y) (h₂ : 0 ≤ dx y z) : 0 ≤ dx x z := by
  apply nonneg_of_mul_nonneg_left _ hy
  exact le_trans (add_nonneg (mul_nonneg h₁ hz.le) (mul_nonneg h₂ hx.le))
    (le_of_eq (by unfold dx;ring))

lemma paid {x y : Law} (hY : y.Y = y.Z) (hc : y.cov = 0)
    (hy : 0 < y.Z) :
    phi x y * x.Z = x.cov*y.Z + dx x y*(x.Z-x.Y) := by
  apply mul_right_cancel₀ hy.ne'
  rw [polarization,hc,dy,hY]
  ring

lemma bracket {a b c d : Law} (ha : 0 < a.Z) (hb : 0 < b.Z)
    (hc : 0 < c.Z) (hd : 0 < d.Z)
    (ha₁ : 0 ≤ dx a b) (ha₂ : 0 ≤ dx c d) :
    a.Z*d.Z*dx b c ≤ dx a d*b.Z*c.Z := by
  apply sub_nonneg.mp
  exact le_trans (add_nonneg (mul_nonneg ha₂ (mul_pos ha hb).le)
    (mul_nonneg ha₁ (mul_pos hd hc).le)) (le_of_eq (by unfold dx;ring))

lemma mixed {a b c d : Law} (ha : 0 < a.Z) (hb : 0 < b.Z)
    (hc : 0 < c.Z) (hd : 0 < d.Z)
    (ca : 0 ≤ a.cov) (cb : 0 ≤ b.cov) (cc : 0 ≤ c.cov) (cd : d.cov = 0)
    (hab : 0 ≤ dx a b) (hac : 0 ≤ dx a c) (hbd : 0 ≤ dx b d) (hcd : 0 ≤ dx c d)
    (hd' : d.Y = d.Z)
    (u : ℝ) (hu : -(a.Z-a.Y) ≤ u) (hv : u ≤ a.Z-a.Y) (he : dy b c = u*d.Z) :
    0 ≤ phi b c + phi a d := by
  have hp := bracket ha hb hc hd hab hcd
  have hn := bracket ha hc hb hd hac hbd
  have hd₀ := trans_dx ha hb hd hab hbd
  have hs := mul_nonneg (mul_nonneg hd₀ hb.le) hc.le
  have h₁ : 0 ≤ a.Z * (dx b c * dy b c) + dx a d*(a.Z-a.Y)*b.Z*c.Z := by
    rw [he]
    rcases le_total 0 u with h | h
    · have h₂ := mul_le_mul_of_nonneg_right hn h
      rw [show dx c b = -dx b c by unfold dx;ring] at h₂
      linarith only [h₂,mul_le_mul_of_nonneg_left hv hs]
    · linarith only [mul_le_mul_of_nonpos_right hp h,mul_le_mul_of_nonneg_left hu hs]
  apply nonneg_of_mul_nonneg_left _ (mul_pos (mul_pos ha hb) hc)
  have hk := polarization b c
  have hl := paid (x:=a) hd' cd hd
  have h₂ := mul_nonneg ha.le (add_nonneg (mul_nonneg cb (sq_nonneg c.Z))
    (mul_nonneg cc (sq_nonneg b.Z)))
  have h₃ := mul_nonneg (mul_nonneg ca hd.le) (mul_pos hb hc).le
  linarith only [h₁,h₂,h₃,congrArg (fun x => a.Z * x) hk,congrArg (fun x => x*b.Z*c.Z) hl]

end Law

end RC.Hub

/- ==== HubFaces ==== -/

/-!
Consequences for lower arm supports and repeated variables. The
preconditions are the same comparisons as in the central coefficient.
-/
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

private structure Eligible (q : ℝ) (z : ℕ → ℝ) : Prop where
  low : 0 < q
  high : q < 1
  nn : ∀ i, 0 ≤ z i
  sep : 0 < z 14
  test : ∀ p ∈ perms, Admissible q (permute p z)

private def id4 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
private def sw23 : List ℕ := [0,2,1,3,4,5,8,11,6,9,12,7,10,13,14]
private def swPairs : List ℕ := [0,5,9,3,13,1,6,7,8,2,11,10,12,4,14]

lemma perm_comp (p r : List ℕ) (h : p ∈ perms) (k : r ∈ perms) :
    ∃ s ∈ perms, ∀ i, turn p (turn r i) = turn s i := by
  have h₀ : ∀ p ∈ perms, ∀ r ∈ perms, ∃ s ∈ perms, r.length = 15 ∧ s.length = 15 ∧
      ∀ i ∈ List.range 16, turn p (turn r i) = turn s i := by decide +kernel
  obtain ⟨s,hs,hr,hs',hh⟩ := h₀ p h r k
  refine ⟨s,hs,fun i => ?_⟩
  by_cases hi : i < 16
  · exact hh i (List.mem_range.mpr hi)
  specialize hh 15 (List.mem_range.mpr (by omega))
  have ev (x : List ℕ) (hx : x.length = 15) : turn x i = turn x 15 := by
    unfold turn
    rw [List.getElem?_eq_none (by omega : x.length ≤ i),List.getElem?_eq_none hx.le]
  rwa [ev r hr,ev s hs']

variable {q : ℝ} {z : ℕ → ℝ}

theorem Eligible.rename (H : Eligible q z) (p : List ℕ) (hp : p ∈ perms) :
    Eligible q (permute p z) := by
  refine ⟨H.low,H.high,fun _ => H.nn _,?_,?_⟩
  · have he : ∀ r ∈ perms, turn r 14 = 14 := by decide +kernel
    rw [permute,he p hp]
    exact H.sep
  intro r hr
  obtain ⟨s,hs,h⟩ := perm_comp _ _ hp hr
  have he : permute r (permute p z) = permute s z :=
    funext fun i => congrArg z (h i)
  rw [he]
  exact H.test s hs

lemma Eligible.base (H : Eligible q z) : Admissible q z := by
  have h := H.test id4 (by decide +kernel)
  simpa [Admissible,permute,id4,turn,w00,x03,x13,x23,x0,y0] using h

lemma old_legal (H : Eligible q z) : 0 ≤ (w00 q z).cov := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := H.base
  exact h

open Law

lemma cross_facts (H : Eligible q z) :
    0 ≤ dx (w00 q z) (w05 q z) ∧ 0 ≤ dy (w00 q z) (w05 q z) ∧
    0 ≤ dx (w00 q z) (w09 q z) ∧
    0 ≤ dx (w05 q z) (w13 q z) ∧ 0 ≤ dx (w09 q z) (w13 q z) ∧
    0 ≤ (w05 q z).fstLower ∧ 0 ≤ (w09 q z).fstLower := by
  obtain ⟨ht,hb,_,_,_,hg,_⟩ := H.base
  obtain ⟨ht',hb',_,_,_,hg',_⟩ := H.test sw23 (by decide +kernel)
  obtain ⟨_,_,_,_,_,hy,_⟩ := H.test swPairs (by decide +kernel)
  refine ⟨hg.trans_eq ?_,hy.trans_eq ?_,hg'.trans_eq ?_,ht'.trans_eq ?_,ht.trans_eq ?_,
    hb'.trans_eq ?_,hb.trans_eq ?_⟩
  all_goals
    simp [dx,dy,Law.X,Law.Y,Law.Z,Law.fstLower,Law.cov,Law.upper,x03,x0,
      w00,w05,w09,w13,permute,sw23,swPairs,turn] <;> ring

lemma y_difference (q : ℝ) (z : ℕ → ℝ) :
    dy (w05 q z) (w09 q z) =
      (z 1 + z 6 + z 7 - (z 2 + z 8 + z 11)) * (w13 q z).Z := by
  simp only [dy,Law.Y,Law.Z,w05,w09,w13]
  ring

lemma lower_to_cov (w : Law) (hn : 0 ≤ w.W + w.U) (hj : 0 ≤ w.J)
    (h : 0 ≤ w.fstLower) : 0 ≤ w.cov := by
  exact le_trans (mul_nonneg hn hj) (sub_nonneg.mp h)

private structure Faces (q : ℝ) (z : ℕ → ℝ) : Prop where
  ca : 0 ≤ (w00 q z).cov
  cg : 0 ≤ (w05 q z).cov
  ag : 0 ≤ phi (w00 q z) (w05 q z)
  atp : 0 ≤ phi (w00 q z) (w13 q z)
  gt : 0 ≤ phi (w05 q z) (w13 q z)
  mixed : 0 ≤ phi (w05 q z) (w09 q z) + phi (w00 q z) (w13 q z)

set_option maxHeartbeats 1400000 in
theorem faces (H : Eligible q z) : Faces q z := by
  obtain ⟨hag,hay,hah,hgt,hht,fg,fh⟩ := cross_facts H
  have hz := H.nn
  have hq := H.low
  have hd := H.sep
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  have h4 := hz 4
  have h5 := hz 5
  have h6 := hz 6
  have h7 := hz 7
  have h8 := hz 8
  have h9 := hz 9
  have h10 := hz 10
  have h11 := hz 11
  have h12 := hz 12
  have h13 := hz 13
  have ca := old_legal H
  have cg : 0 ≤ (w05 q z).cov := lower_to_cov _ (by simp only [w05]; positivity)
    (by simp only [w05]; positivity) fg
  have ch : 0 ≤ (w09 q z).cov := lower_to_cov _ (by simp only [w09]; positivity)
    (by simp only [w09]; positivity) fh
  have ct : (w13 q z).cov = 0 := by simp [Law.cov,w13]
  have pa : 0 < (w00 q z).Z := by simp only [Law.Z,w00]; positivity
  have pg : 0 < (w05 q z).Z := by simp only [Law.Z,w05]; positivity
  have ph : 0 < (w09 q z).Z := by simp only [Law.Z,w09]; positivity
  have pt : 0 < (w13 q z).Z := by simp only [Law.Z,w13]; positivity
  have yt : (w13 q z).Y = (w13 q z).Z := by simp [Law.Z,Law.Y,w13]
  have heat (w : Law) (h : 0 ≤ w.D + w.U) : 0 ≤ dy w (w13 q z) := by
    rw [dy,yt]
    exact le_trans (mul_nonneg h pt.le) (le_of_eq (by unfold Law.Z Law.Y; ring))
  refine ⟨ca,cg,aligned pa pg ca cg hag hay,
    aligned pa pt ca ct.symm.le (trans_dx pa pg pt hag hgt)
      (heat _ (by simp only [w00];positivity)),
    aligned pg pt cg ct.symm.le hgt (heat _ (by simp only [w05];positivity)),
    mixed pa pg ph pt ca cg ch ct hag hah hgt hht yt _ ?_ ?_ (y_difference q z)⟩
  all_goals simp only [Law.Z,Law.Y,w00];linarith

end RC.Hub

/- ==== HubCopies ==== -/

/-! Repeated-arm terms reduced to insertion of a test copy.
Compare Lijia Liu, extremal sign report, §5.1 (15). -/

open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base
variable {q : ℝ} {z : ℕ → ℝ}

private def Law.insertX (q : ℝ) (v : Law) : Law :=
  ⟨0,v.D+q*v.U-v.J,0,v.V+q*v.W+v.J,0⟩

private def Law.fee (v w : Law) := (v.D+v.V)*w.J + (w.D+w.V)*v.J

lemma phi_comm (x y : Law) : phi x y = phi y x := by unfold phi; ring

lemma copy (q : ℝ) (x y : Law) :
    phi x (y.insertX q) + phi (x.insertX q) y = q*phi x y + x.fee y := by
  simp only [phi,Law.insertX,Law.fee]
  ring

lemma copy_self (q : ℝ) (x : Law) :
    phi x (x.insertX q) = q*x.cov + (x.D+x.V)*x.J := by
  simp only [phi,Law.insertX,Law.cov]
  ring

lemma copies (q : ℝ) (z : ℕ → ℝ) :
    w03 q z = (w00 q z).insertX q ∧
    w07 q z = (w05 q z).insertX q ∧
    w11 q z = (w09 q z).insertX q ∧
    w15 q z = (w13 q z).insertX q := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply law_ext <;>
    simp [w03,w00,w07,w05,w11,w09,w15,w13,Law.insertX] <;> ring

private structure Costs (q : ℝ) (z : ℕ → ℝ) : Prop where
  own : 0 ≤ phi (w00 q z) (w03 q z)
  two : 0 ≤ phi (w00 q z) (w07 q z) + phi (w03 q z) (w05 q z)
  three : 0 ≤ phi (w00 q z) (w15 q z) + phi (w03 q z) (w13 q z) +
              phi (w05 q z) (w11 q z) + phi (w07 q z) (w09 q z)
  both : 0 ≤ phi (w05 q z) (w15 q z) + phi (w07 q z) (w13 q z)

set_option maxHeartbeats 1100000 in
theorem costs (H : Eligible q z) : Costs q z := by
  have f := faces H
  obtain ⟨a,b,c,d⟩ := copies q z
  have hq := H.low
  have hd := H.sep
  have hz := H.nn
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  have h4 := hz 4
  have h5 := hz 5
  have h6 := hz 6
  have h7 := hz 7
  have h8 := hz 8
  have h9 := hz 9
  have h10 := hz 10
  have h11 := hz 11
  have h12 := hz 12
  have h13 := hz 13
  have e₀ : 0 ≤ ((w00 q z).D + (w00 q z).V) * (w00 q z).J := by
    simp only [w00]
    positivity
  have e₁ : 0 ≤ (w00 q z).fee (w05 q z) := by simp only [Law.fee,w00,w05]; positivity
  have e₂ : 0 ≤ (w00 q z).fee (w13 q z) := by simp only [Law.fee,w00,w13]; positivity
  have e₃ : 0 ≤ (w05 q z).fee (w09 q z) := by simp only [Law.fee,w05,w09]; positivity
  have e₄ : 0 ≤ (w05 q z).fee (w13 q z) := by simp only [Law.fee,w05,w13]; positivity
  constructor
  · rw [a,copy_self]
    exact add_nonneg (mul_nonneg hq.le f.ca) e₀
  · rw [a,b,copy]
    exact add_nonneg (mul_nonneg hq.le f.ag) e₁
  · rw [a,b,c,d,copy,add_assoc,copy]
    linarith only [mul_nonneg hq.le f.mixed,e₂,e₃]
  · rw [d,b,copy]
    exact add_nonneg (mul_nonneg hq.le f.gt) e₄

end RC.Hub

/- ==== HubAll ==== -/

/-! The 81 coefficients grouped by the four arm multiplicities.
Each comparison uses the indicated rotation of the analytic
inequalities, or the mixed coefficient certificate. -/
open Finset
namespace RC.Hub

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
private def book (q : ℝ) (z : ℕ → ℝ) : ℕ → Law
  | 3 => w03 q z
  | 5 => w05 q z
  | 6 => w06 q z
  | 7 => w07 q z
  | 9 => w09 q z
  | 10 => w10 q z
  | 11 => w11 q z
  | 12 => w12 q z
  | 13 => w13 q z
  | 14 => w14 q z
  | 15 => w15 q z
  | _ => w00 q z

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
private abbrev Term := (ℕ × ℕ × ℕ × ℕ) × ℝ

variable {q : ℝ} {z : ℕ → ℝ}

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_0 (H : Eligible q z) :
    0 ≤ (w00 q z).cov := by
  exact (faces H).ca

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_1 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w00 q z) := by
  have h := (faces H).ca
  unfold phi
  unfold Law.cov at h
  linarith only [h]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_2 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w12 q z) := by
  have h := (costs (H.rename [0, 5, 9, 3, 13, 1, 6, 7, 8, 2, 11, 10, 12, 4, 14] (by decide +kernel))).own
  refine h.trans_eq ?_
  simp [phi,w00,w03,w12,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_3 (_H : Eligible q z) :
    0 ≤ (w12 q z).cov := by
  simp [Law.cov,w12]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_4 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w10 q z) := by
  have h := (faces (H.rename [0, 2, 1, 3, 4, 9, 6, 12, 8, 5, 11, 10, 7, 13, 14] (by decide +kernel))).ag
  refine h.trans_eq ?_
  simp [phi,w00,w05,w10,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_5 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w06 q z) := by
  have h := (faces (H.rename [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14] (by decide +kernel))).ag
  refine h.trans_eq ?_
  simp [phi,w00,w05,w06,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_6 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w14 q z) := by
  have h := (faces (H.rename [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14] (by decide +kernel))).atp
  refine h.trans_eq ?_
  simp [phi,w00,w13,w14,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_7 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w14 q z) + phi (w10 q z) (w12 q z) := by
  have h := (costs (H.rename [0, 9, 5, 3, 13, 2, 6, 12, 8, 1, 10, 11, 7, 4, 14] (by decide +kernel))).two
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w07,w10,w12,w14,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_8 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w14 q z) + phi (w06 q z) (w12 q z) := by
  have h := (costs (H.rename [0, 9, 5, 3, 13, 1, 8, 10, 6, 2, 12, 7, 11, 4, 14] (by decide +kernel))).two
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w06,w07,w12,w14,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_9 (_H : Eligible q z) :
    0 ≤ phi (w12 q z) (w14 q z) := by
  simp [phi,w12,w14]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_10 (H : Eligible q z) :
    0 ≤ (w10 q z).cov := by
  have h := (faces (H.rename [0, 2, 1, 3, 4, 9, 6, 12, 8, 5, 11, 10, 7, 13, 14] (by decide +kernel))).cg
  refine h.trans_eq ?_
  simp [Law.cov,w05,w10,turn,permute]
  ring_nf
  simp

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_11 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w14 q z) + phi (w06 q z) (w10 q z) := by
  have h := (faces (H.rename [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14] (by decide +kernel))).mixed
  refine h.trans_eq ?_
  simp [phi,w00,w05,w06,w09,w10,w13,w14,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_12 (H : Eligible q z) :
    0 ≤ phi (w10 q z) (w14 q z) := by
  have h := (faces (H.rename [0, 2, 1, 3, 4, 9, 6, 12, 8, 5, 11, 10, 7, 13, 14] (by decide +kernel))).gt
  refine h.trans_eq ?_
  simp [phi,w05,w10,w13,w14,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_13 (H : Eligible q z) :
    0 ≤ (w06 q z).cov := by
  have h := (faces (H.rename [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14] (by decide +kernel))).cg
  refine h.trans_eq ?_
  simp [Law.cov,w05,w06,turn,permute]
  ring_nf
  simp

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_14 (H : Eligible q z) :
    0 ≤ phi (w06 q z) (w14 q z) := by
  have h := (faces (H.rename [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14] (by decide +kernel))).gt
  refine h.trans_eq ?_
  simp [phi,w05,w06,w13,w14,turn,permute]
  ring_nf
  simp

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_15 (_H : Eligible q z) :
    0 ≤ (w14 q z).cov := by
  simp [Law.cov,w14]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_16 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w09 q z) := by
  have h := (faces (H.rename [0, 2, 1, 3, 4, 5, 8, 11, 6, 9, 12, 7, 10, 13, 14] (by decide +kernel))).ag
  refine h.trans_eq ?_
  simp [phi,w00,w05,w09,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_17 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w05 q z) := by
  exact (faces H).ag

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_18 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w13 q z) := by
  exact (faces H).atp

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_19 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w13 q z) + phi (w09 q z) (w12 q z) := by
  have h := (costs (H.rename [0, 5, 9, 3, 13, 2, 8, 11, 6, 1, 7, 12, 10, 4, 14] (by decide +kernel))).two
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w07,w09,w12,w13,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_20 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w13 q z) + phi (w05 q z) (w12 q z) := by
  have h := (costs (H.rename [0, 5, 9, 3, 13, 1, 6, 7, 8, 2, 11, 10, 12, 4, 14] (by decide +kernel))).two
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w07,w12,w13,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_21 (_H : Eligible q z) :
    0 ≤ phi (w12 q z) (w13 q z) := by
  simp [phi,w12,w13]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_22 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w03 q z) := by
  exact (costs H).own

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_23 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w11 q z) := by
  have h := (faces (H.rename [0, 5, 9, 3, 13, 2, 8, 11, 6, 1, 7, 12, 10, 4, 14] (by decide +kernel))).atp
  refine h.trans_eq ?_
  simp [phi,w00,w11,w13,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_24 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w11 q z) + phi (w09 q z) (w10 q z) := by
  have h := (faces (H.rename [0, 5, 9, 3, 13, 2, 8, 11, 6, 1, 7, 12, 10, 4, 14] (by decide +kernel))).mixed
  refine h.trans_eq ?_
  simp [phi,w00,w05,w09,w10,w11,w13,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_25 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w07 q z) := by
  have h := (faces (H.rename [0, 5, 9, 3, 13, 1, 6, 7, 8, 2, 11, 10, 12, 4, 14] (by decide +kernel))).atp
  refine h.trans_eq ?_
  simp [phi,w00,w07,w13,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_26 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w15 q z) + phi (w09 q z) (w14 q z) + phi (w10 q z) (w13 q z) + phi (w11 q z) (w12 q z) := by
  have h := (costs (H.rename [0, 5, 9, 3, 13, 2, 8, 11, 6, 1, 7, 12, 10, 4, 14] (by decide +kernel))).three
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w07,w09,w10,w11,w12,w13,w14,w15,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_27 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w07 q z) + phi (w05 q z) (w06 q z) := by
  have h := (faces (H.rename [0, 5, 9, 3, 13, 1, 6, 7, 8, 2, 11, 10, 12, 4, 14] (by decide +kernel))).mixed
  refine h.trans_eq ?_
  simp [phi,w00,w05,w06,w07,w09,w13,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_28 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w15 q z) + phi (w05 q z) (w14 q z) + phi (w06 q z) (w13 q z) + phi (w07 q z) (w12 q z) := by
  have h := (costs (H.rename [0, 5, 9, 3, 13, 1, 6, 7, 8, 2, 11, 10, 12, 4, 14] (by decide +kernel))).three
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w06,w07,w09,w11,w12,w13,w14,w15,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_29 (_H : Eligible q z) :
    0 ≤ phi (w12 q z) (w15 q z) := by
  simp [phi,w12,w15]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_30 (_H : Eligible q z) :
    0 ≤ phi (w13 q z) (w14 q z) := by
  simp [phi,w13,w14]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_31 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w11 q z) + phi (w03 q z) (w10 q z) := by
  have h := (costs (H.rename [0, 2, 1, 3, 4, 9, 6, 12, 8, 5, 11, 10, 7, 13, 14] (by decide +kernel))).two
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w07,w10,w11,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_32 (H : Eligible q z) :
    0 ≤ phi (w10 q z) (w11 q z) := by
  have h := (faces (H.rename [0, 9, 5, 3, 13, 2, 6, 12, 8, 1, 10, 11, 7, 4, 14] (by decide +kernel))).gt
  refine h.trans_eq ?_
  simp [phi,w05,w10,w11,w13,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_33 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w07 q z) + phi (w03 q z) (w06 q z) := by
  have h := (costs (H.rename [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14] (by decide +kernel))).two
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w06,w07,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_34 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w15 q z) + phi (w03 q z) (w14 q z) + phi (w06 q z) (w11 q z) + phi (w07 q z) (w10 q z) := by
  have h := (costs (H.rename [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14] (by decide +kernel))).three
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w06,w07,w09,w10,w11,w13,w14,w15,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_35 (H : Eligible q z) :
    0 ≤ phi (w10 q z) (w15 q z) + phi (w11 q z) (w14 q z) := by
  have h := (costs (H.rename [0, 2, 1, 3, 4, 9, 6, 12, 8, 5, 11, 10, 7, 13, 14] (by decide +kernel))).both
  refine h.trans_eq ?_
  simp [phi,w05,w07,w10,w11,w13,w14,w15,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_36 (H : Eligible q z) :
    0 ≤ phi (w06 q z) (w07 q z) := by
  have h := (faces (H.rename [0, 9, 5, 3, 13, 1, 8, 10, 6, 2, 12, 7, 11, 4, 14] (by decide +kernel))).gt
  refine h.trans_eq ?_
  simp [phi,w05,w06,w07,w13,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_37 (H : Eligible q z) :
    0 ≤ phi (w06 q z) (w15 q z) + phi (w07 q z) (w14 q z) := by
  have h := (costs (H.rename [0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14] (by decide +kernel))).both
  refine h.trans_eq ?_
  simp [phi,w05,w06,w07,w13,w14,w15,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_38 (_H : Eligible q z) :
    0 ≤ phi (w14 q z) (w15 q z) := by
  simp [phi,w14,w15]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_39 (H : Eligible q z) :
    0 ≤ (w09 q z).cov := by
  have h := (faces (H.rename [0, 2, 1, 3, 4, 5, 8, 11, 6, 9, 12, 7, 10, 13, 14] (by decide +kernel))).cg
  refine h.trans_eq ?_
  simp [Law.cov,w05,w09,turn,permute]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_40 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w13 q z) + phi (w05 q z) (w09 q z) := by
  have h := (faces (H.rename [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (by decide +kernel))).mixed
  refine h.trans_eq ?_
  simp [phi,w00,w05,w09,w13,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_41 (H : Eligible q z) :
    0 ≤ phi (w09 q z) (w13 q z) := by
  have h := (faces (H.rename [0, 2, 1, 3, 4, 5, 8, 11, 6, 9, 12, 7, 10, 13, 14] (by decide +kernel))).gt
  refine h.trans_eq ?_
  simp [phi,w05,w09,w13,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_42 (H : Eligible q z) :
    0 ≤ (w05 q z).cov := by
  exact (faces H).cg

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_43 (H : Eligible q z) :
    0 ≤ phi (w05 q z) (w13 q z) := by
  exact (faces H).gt

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_44 (_H : Eligible q z) :
    0 ≤ (w13 q z).cov := by
  simp [Law.cov,w13]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_45 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w11 q z) + phi (w03 q z) (w09 q z) := by
  have h := (costs (H.rename [0, 2, 1, 3, 4, 5, 8, 11, 6, 9, 12, 7, 10, 13, 14] (by decide +kernel))).two
  refine h.trans_eq ?_
  simp [phi,w00,w03,w05,w07,w09,w11,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_46 (H : Eligible q z) :
    0 ≤ phi (w09 q z) (w11 q z) := by
  have h := (faces (H.rename [0, 5, 9, 3, 13, 2, 8, 11, 6, 1, 7, 12, 10, 4, 14] (by decide +kernel))).gt
  refine h.trans_eq ?_
  simp [phi,w05,w09,w11,w13,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_47 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w07 q z) + phi (w03 q z) (w05 q z) := by
  exact (costs H).two

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_48 (H : Eligible q z) :
    0 ≤ phi (w00 q z) (w15 q z) + phi (w03 q z) (w13 q z) + phi (w05 q z) (w11 q z) + phi (w07 q z) (w09 q z) := by
  exact (costs H).three

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_49 (H : Eligible q z) :
    0 ≤ phi (w09 q z) (w15 q z) + phi (w11 q z) (w13 q z) := by
  have h := (costs (H.rename [0, 2, 1, 3, 4, 5, 8, 11, 6, 9, 12, 7, 10, 13, 14] (by decide +kernel))).both
  refine h.trans_eq ?_
  simp [phi,w05,w07,w09,w11,w13,w15,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_50 (H : Eligible q z) :
    0 ≤ phi (w05 q z) (w07 q z) := by
  have h := (faces (H.rename [0, 5, 9, 3, 13, 1, 6, 7, 8, 2, 11, 10, 12, 4, 14] (by decide +kernel))).gt
  refine h.trans_eq ?_
  simp [phi,w05,w07,w13,turn,permute]
  ring

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma minor_51 (H : Eligible q z) :
    0 ≤ phi (w05 q z) (w15 q z) + phi (w07 q z) (w13 q z) := by
  exact (costs H).both

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_52 (_H : Eligible q z) :
    0 ≤ phi (w13 q z) (w15 q z) := by
  simp [phi,w13,w15]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_53 (_H : Eligible q z) :
    0 ≤ (w03 q z).cov := by
  simp [Law.cov,w03]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_54 (_H : Eligible q z) :
    0 ≤ phi (w03 q z) (w11 q z) := by
  simp [phi,w03,w11]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_55 (_H : Eligible q z) :
    0 ≤ (w11 q z).cov := by
  simp [Law.cov,w11]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_56 (_H : Eligible q z) :
    0 ≤ phi (w03 q z) (w07 q z) := by
  simp [phi,w03,w07]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_57 (_H : Eligible q z) :
    0 ≤ phi (w03 q z) (w15 q z) := by
  simp [phi,w03,w15]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_58 (_H : Eligible q z) :
    0 ≤ phi (w07 q z) (w11 q z) := by
  simp [phi,w07,w11]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_59 (_H : Eligible q z) :
    0 ≤ phi (w11 q z) (w15 q z) := by
  simp [phi,w11,w15]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_60 (_H : Eligible q z) :
    0 ≤ (w07 q z).cov := by
  simp [Law.cov,w07]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_61 (_H : Eligible q z) :
    0 ≤ phi (w07 q z) (w15 q z) := by
  simp [phi,w07,w15]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
lemma zero_62 (_H : Eligible q z) :
    0 ≤ (w15 q z).cov := by
  simp [Law.cov,w15]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
private def coefficients (B : ℕ → Law) : List Term :=
  [
    ((0,0,0,0), (B 0).cov),
    ((0,0,0,1), phi (B 0) (B 0)),
    ((0,0,0,2), (B 0).cov),
    ((0,0,1,0), phi (B 0) (B 0)),
    ((0,0,1,1), phi (B 0) (B 0) + phi (B 0) (B 12)),
    ((0,0,1,2), phi (B 0) (B 12)),
    ((0,0,2,0), (B 0).cov),
    ((0,0,2,1), phi (B 0) (B 12)),
    ((0,0,2,2), (B 12).cov),
    ((0,1,0,0), phi (B 0) (B 0)),
    ((0,1,0,1), phi (B 0) (B 0) + phi (B 0) (B 10)),
    ((0,1,0,2), phi (B 0) (B 10)),
    ((0,1,1,0), phi (B 0) (B 0) + phi (B 0) (B 6)),
    ((0,1,1,1), phi (B 0) (B 6) + phi (B 0) (B 10) + phi (B 0) (B 12) + phi (B 0) (B 14)),
    ((0,1,1,2), phi (B 0) (B 14) + phi (B 10) (B 12)),
    ((0,1,2,0), phi (B 0) (B 6)),
    ((0,1,2,1), phi (B 0) (B 14) + phi (B 6) (B 12)),
    ((0,1,2,2), phi (B 12) (B 14)),
    ((0,2,0,0), (B 0).cov),
    ((0,2,0,1), phi (B 0) (B 10)),
    ((0,2,0,2), (B 10).cov),
    ((0,2,1,0), phi (B 0) (B 6)),
    ((0,2,1,1), phi (B 0) (B 14) + phi (B 6) (B 10)),
    ((0,2,1,2), phi (B 10) (B 14)),
    ((0,2,2,0), (B 6).cov),
    ((0,2,2,1), phi (B 6) (B 14)),
    ((0,2,2,2), (B 14).cov),
    ((1,0,0,0), phi (B 0) (B 0)),
    ((1,0,0,1), phi (B 0) (B 0) + phi (B 0) (B 9)),
    ((1,0,0,2), phi (B 0) (B 9)),
    ((1,0,1,0), phi (B 0) (B 0) + phi (B 0) (B 5)),
    ((1,0,1,1), phi (B 0) (B 5) + phi (B 0) (B 9) + phi (B 0) (B 12) + phi (B 0) (B 13)),
    ((1,0,1,2), phi (B 0) (B 13) + phi (B 9) (B 12)),
    ((1,0,2,0), phi (B 0) (B 5)),
    ((1,0,2,1), phi (B 0) (B 13) + phi (B 5) (B 12)),
    ((1,0,2,2), phi (B 12) (B 13)),
    ((1,1,0,0), phi (B 0) (B 0) + phi (B 0) (B 3)),
    ((1,1,0,1), phi (B 0) (B 3) + phi (B 0) (B 9) + phi (B 0) (B 10) + phi (B 0) (B 11)),
    ((1,1,0,2), phi (B 0) (B 11) + phi (B 9) (B 10)),
    ((1,1,1,0), phi (B 0) (B 3) + phi (B 0) (B 5) + phi (B 0) (B 6) + phi (B 0) (B 7)),
    ((1,1,1,1), phi (B 0) (B 15) + phi (B 0) (B 14) + phi (B 0) (B 13) + phi (B 3) (B 12) + phi (B 0) (B 11) + phi (B 5) (B 10) + phi (B 6) (B 9) + phi (B 7) (B 0)),
    ((1,1,1,2), phi (B 0) (B 15) + phi (B 9) (B 14) + phi (B 10) (B 13) + phi (B 11) (B 12)),
    ((1,1,2,0), phi (B 0) (B 7) + phi (B 5) (B 6)),
    ((1,1,2,1), phi (B 0) (B 15) + phi (B 5) (B 14) + phi (B 6) (B 13) + phi (B 7) (B 12)),
    ((1,1,2,2), phi (B 12) (B 15) + phi (B 13) (B 14)),
    ((1,2,0,0), phi (B 0) (B 3)),
    ((1,2,0,1), phi (B 0) (B 11) + phi (B 3) (B 10)),
    ((1,2,0,2), phi (B 10) (B 11)),
    ((1,2,1,0), phi (B 0) (B 7) + phi (B 3) (B 6)),
    ((1,2,1,1), phi (B 0) (B 15) + phi (B 3) (B 14) + phi (B 6) (B 11) + phi (B 7) (B 10)),
    ((1,2,1,2), phi (B 10) (B 15) + phi (B 11) (B 14)),
    ((1,2,2,0), phi (B 6) (B 7)),
    ((1,2,2,1), phi (B 6) (B 15) + phi (B 7) (B 14)),
    ((1,2,2,2), phi (B 14) (B 15)),
    ((2,0,0,0), (B 0).cov),
    ((2,0,0,1), phi (B 0) (B 9)),
    ((2,0,0,2), (B 9).cov),
    ((2,0,1,0), phi (B 0) (B 5)),
    ((2,0,1,1), phi (B 0) (B 13) + phi (B 5) (B 9)),
    ((2,0,1,2), phi (B 9) (B 13)),
    ((2,0,2,0), (B 5).cov),
    ((2,0,2,1), phi (B 5) (B 13)),
    ((2,0,2,2), (B 13).cov),
    ((2,1,0,0), phi (B 0) (B 3)),
    ((2,1,0,1), phi (B 0) (B 11) + phi (B 3) (B 9)),
    ((2,1,0,2), phi (B 9) (B 11)),
    ((2,1,1,0), phi (B 0) (B 7) + phi (B 3) (B 5)),
    ((2,1,1,1), phi (B 0) (B 15) + phi (B 3) (B 13) + phi (B 5) (B 11) + phi (B 7) (B 9)),
    ((2,1,1,2), phi (B 9) (B 15) + phi (B 11) (B 13)),
    ((2,1,2,0), phi (B 5) (B 7)),
    ((2,1,2,1), phi (B 5) (B 15) + phi (B 7) (B 13)),
    ((2,1,2,2), phi (B 13) (B 15)),
    ((2,2,0,0), (B 3).cov),
    ((2,2,0,1), phi (B 3) (B 11)),
    ((2,2,0,2), (B 11).cov),
    ((2,2,1,0), phi (B 3) (B 7)),
    ((2,2,1,1), phi (B 3) (B 15) + phi (B 7) (B 11)),
    ((2,2,1,2), phi (B 11) (B 15)),
    ((2,2,2,0), (B 7).cov),
    ((2,2,2,1), phi (B 7) (B 15)),
    ((2,2,2,2), (B 15).cov)
  ]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 12000 in
theorem all_coefficients3 (H : Eligible q z) :
    ∀ a ∈ coefficients (book q z), a.1 ≠ (1,1,1,1) → 0 ≤ a.2 := by
  simp only [coefficients,List.forall_mem_cons]
  exact ⟨
    fun _ => minor_0 H,
    fun _ => minor_1 H,
    fun _ => minor_0 H,
    fun _ => minor_1 H,
    fun _ => add_nonneg (minor_1 H) (minor_2 H),
    fun _ => minor_2 H,
    fun _ => minor_0 H,
    fun _ => minor_2 H,
    fun _ => zero_3 H,
    fun _ => minor_1 H,
    fun _ => add_nonneg (minor_1 H) (minor_4 H),
    fun _ => minor_4 H,
    fun _ => add_nonneg (minor_1 H) (minor_5 H),
    fun _ => add_nonneg (add_nonneg (add_nonneg (minor_5 H) (minor_4 H)) (minor_2 H)) (minor_6 H),
    fun _ => minor_7 H,
    fun _ => minor_5 H,
    fun _ => minor_8 H,
    fun _ => zero_9 H,
    fun _ => minor_0 H,
    fun _ => minor_4 H,
    fun _ => minor_10 H,
    fun _ => minor_5 H,
    fun _ => minor_11 H,
    fun _ => minor_12 H,
    fun _ => minor_13 H,
    fun _ => minor_14 H,
    fun _ => zero_15 H,
    fun _ => minor_1 H,
    fun _ => add_nonneg (minor_1 H) (minor_16 H),
    fun _ => minor_16 H,
    fun _ => add_nonneg (minor_1 H) (minor_17 H),
    fun _ => add_nonneg (add_nonneg (add_nonneg (minor_17 H) (minor_16 H)) (minor_2 H)) (minor_18 H),
    fun _ => minor_19 H,
    fun _ => minor_17 H,
    fun _ => minor_20 H,
    fun _ => zero_21 H,
    fun _ => add_nonneg (minor_1 H) (minor_22 H),
    fun _ => add_nonneg (add_nonneg (add_nonneg (minor_22 H) (minor_16 H)) (minor_4 H)) (minor_23 H),
    fun _ => minor_24 H,
    fun _ => add_nonneg (add_nonneg (add_nonneg (minor_22 H) (minor_17 H)) (minor_5 H)) (minor_25 H),
    fun h => absurd rfl h,
    fun _ => minor_26 H,
    fun _ => minor_27 H,
    fun _ => minor_28 H,
    fun _ => add_nonneg (zero_29 H) (zero_30 H),
    fun _ => minor_22 H,
    fun _ => minor_31 H,
    fun _ => minor_32 H,
    fun _ => minor_33 H,
    fun _ => minor_34 H,
    fun _ => minor_35 H,
    fun _ => minor_36 H,
    fun _ => minor_37 H,
    fun _ => zero_38 H,
    fun _ => minor_0 H,
    fun _ => minor_16 H,
    fun _ => minor_39 H,
    fun _ => minor_17 H,
    fun _ => minor_40 H,
    fun _ => minor_41 H,
    fun _ => minor_42 H,
    fun _ => minor_43 H,
    fun _ => zero_44 H,
    fun _ => minor_22 H,
    fun _ => minor_45 H,
    fun _ => minor_46 H,
    fun _ => minor_47 H,
    fun _ => minor_48 H,
    fun _ => minor_49 H,
    fun _ => minor_50 H,
    fun _ => minor_51 H,
    fun _ => zero_52 H,
    fun _ => zero_53 H,
    fun _ => zero_54 H,
    fun _ => zero_55 H,
    fun _ => zero_56 H,
    fun _ => add_nonneg (zero_57 H) (zero_58 H),
    fun _ => zero_59 H,
    fun _ => zero_60 H,
    fun _ => zero_61 H,
    fun _ => zero_62 H,
    by simp⟩

end RC.Hub

/- ==== HubExpand ==== -/

/-! Polynomial identity for the full covariance numerator. -/
namespace RC.Hub

private def sumAt (B : ℕ → Law) (y : Quad ℝ) (f : Law → ℝ) : ℝ :=
  f (B 0) +
  y 0 * f (B 0) +
  y 1 * f (B 0) +
  y 0 * y 1 * f (B 3) +
  y 2 * f (B 0) +
  y 0 * y 2 * f (B 5) +
  y 1 * y 2 * f (B 6) +
  y 0 * y 1 * y 2 * f (B 7) +
  y 3 * f (B 0) +
  y 0 * y 3 * f (B 9) +
  y 1 * y 3 * f (B 10) +
  y 0 * y 1 * y 3 * f (B 11) +
  y 2 * y 3 * f (B 12) +
  y 0 * y 2 * y 3 * f (B 13) +
  y 1 * y 2 * y 3 * f (B 14) +
  y 0 * y 1 * y 2 * y 3 * f (B 15)

private def numerator (B : ℕ → Law) (y : Quad ℝ) : ℝ :=
  sumAt B y Law.D * sumAt B y Law.W - sumAt B y Law.U * sumAt B y Law.V

private def monomial (y : Quad ℝ) (t : Term) : ℝ :=
  t.2 * (y 0)^t.1.1 * (y 1)^t.1.2.1 * (y 2)^t.1.2.2.1 * (y 3)^t.1.2.2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
theorem expand_all (B : ℕ → Law) (y : Quad ℝ) :
    numerator B y = ((coefficients B).map (monomial y)).sum := by
  simp only [numerator,sumAt,coefficients,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,monomial,phi,Law.cov]
  ring

theorem arm_nonneg3 {q : ℝ} {z : ℕ → ℝ} (H : Eligible q z) (y : Quad ℝ)
    (hy : ∀ i, 0 ≤ y i) (hmiss : ∃ i : Fin 4, y i = 0) : 0 ≤ numerator (book q z) y := by
  rw [expand_all]
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  by_cases h1111 : t.1 = (1, 1, 1, 1)
  · rcases hmiss with ⟨i, hi⟩
    unfold monomial
    rw [h1111]
    have h0 : t.2 * (y 0)^1 * (y 1)^1 * (y 2)^1 * (y 3)^1 = 0 := by
      rcases i with ⟨k, hk⟩
      interval_cases k
      · have h' : y 0 = 0 := hi; simp [h']
      · have h' : y 1 = 0 := hi; simp [h']
      · have h' : y 2 = 0 := hi; simp [h']
      · have h' : y 3 = 0 := hi; simp [h']
    exact le_of_eq h0.symm
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (all_coefficients3 H t ht h1111) (pow_nonneg (hy 0) _)) (pow_nonneg (hy 1) _))
        (pow_nonneg (hy 2) _)) (pow_nonneg (hy 3) _)

end RC.Hub

/- ==== HubIsolate ==== -/

/-! Remove an isolated vertex after conditioning on its incident arms.
The missing-endpoint and pendant lemmas are adapted from @0thomas's R2. -/
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

variable {V : Type*}

/-- An isolated vertex and any distinct vertex are in different components. -/
lemma missing_endpoint {K : Finset (Sym2 V)} {v w : V} (hv : ∀ t, s(v,t) ∉ K) (hw : v ≠ w) :
    ¬ CE v w K := by
  intro hc
  have eq := walk_const (fun t => v = t) (by
    intro x y he
    have hx : v ≠ x := fun h => hv y (by rwa [h])
    have hy : v ≠ y := fun h => hv x (by rwa [h,Sym2.eq_swap])
    simp [hx,hy]) hc
  exact hw (eq.mp rfl)

lemma pendant [DecidableEq V] {K : Finset (Sym2 V)} {v w a b : V}
    (hv : ∀ t, s(v,t) ∉ K) (ha : v ≠ a) (hb : v ≠ b) :
    CE a b (insert s(v,w) K) ↔ CE a b K := by
  refine ⟨fun hc => ?_, inc_conn (subset_insert _ _)⟩
  let p := (spanningGraph K).connectedComponentMk
  let g (t : V) := if v = t then p w else p t
  have hw : g v = g w := by simp [g]
  have h : g a = g b := by
    refine walk_const g ?_ hc
    intro x y he
    rcases mem_insert.mp he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hw
      · exact hw.symm
    · have hx : v ≠ x := fun h => hv y (by rwa [h])
      have hy : v ≠ y := fun h => hv x (by rwa [h,Sym2.eq_swap])
      simp only [g,if_neg hx,if_neg hy]
      exact SimpleGraph.ConnectedComponent.sound (mem_conn he)
  simp only [g,if_neg ha,if_neg hb] at h
  exact SimpleGraph.ConnectedComponent.exact h


variable [DecidableEq V]
private def redirect (v b x : V) := if x = v then b else x

variable [Finite V]

private structure Shrinks (v b : V) (A F : Ed V) : Prop where
  count : CC A + 1 = CC F
  paths : ∀ x y, CE x y A ↔ CE (redirect v b x) (redirect v b y) F

variable {A F : Ed V} {v b : V}

theorem first_arm (hv : ∀ x, s(v,x) ∉ F) (hb : v ≠ b) :
    Shrinks v b (insert s(v,b) F) F := by
  refine ⟨by simpa only [if_neg (missing_endpoint hv hb)] using count_insert F v b,?_⟩
  intro x y
  have hi : CE v b (insert s(v,b) F) := mem_conn (mem_insert_self _ _)
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst x; subst y
    exact iff_of_true SimpleGraph.Reachable.rfl SimpleGraph.Reachable.rfl
  · subst x
    simp only [redirect,if_true,if_neg hy]
    rw [← pendant (w:=b) hv hb (Ne.symm hy)]
    exact ⟨fun h => hi.symm.trans h,fun h => hi.trans h⟩
  · subst y
    simp only [redirect,if_true,if_neg hx]
    rw [← pendant (w:=b) hv (Ne.symm hx) hb]
    exact ⟨fun h => h.trans hi,fun h => h.trans hi.symm⟩
  simp only [redirect,if_neg hx,if_neg hy]
  exact pendant hv (Ne.symm hx) (Ne.symm hy)

lemma Shrinks.arm (h : Shrinks v b A F) (u : V) (hu : u ≠ v) :
    Shrinks v b (insert s(v,u) A) (insert s(b,u) F) := by
  have he := h.paths v u
  simp only [redirect,if_true,if_neg hu] at he
  constructor
  · have h₁ := count_insert A v u
    have h₂ := count_insert F b u
    have h₃ := h.count
    simp only [he] at h₁
    omega
  · intro x y
    simp only [conn_add_edge,h.paths,redirect,if_true,if_neg hu]

private def addArms (v : V) (a : Quad V) : List (Fin 4) → Ed V
  | [] => ∅
  | i::rest => insert s(v,a i) (addArms v a rest)

lemma branch (a : Quad V) (i : Fin 4) (L : List (Fin 4))
    (hv : ∀ x, s(v,x) ∉ F) (hn : ∀ j, a j ≠ v) :
    Shrinks v (a i) (addArms v a (L ++ [i]) ∪ F)
      (pins a (L.map (fun j => (i,j))) ∪ F) := by
  induction L with
  | nil =>
    simp only [List.nil_append,addArms,List.map_nil,pins,insert_union,empty_union]
    exact first_arm hv (hn i).symm
  | cons j L ih =>
    simp only [List.cons_append,addArms,List.map_cons,pins,insert_union]
    exact ih.arm _ (hn j)

private def Watches (a : Quad V) (X : Event V) : Prop :=
  ∀ U W, (CE (a 0) (a 1) U ↔ CE (a 0) (a 1) W) →
    (CE (a 2) (a 3) U ↔ CE (a 2) (a 3) W) → (X U ↔ X W)

theorem collapse (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v : V) (a : Quad V)
    (hv : ∀ x, s(v,x) ∉ E) (hn : ∀ j, a j ≠ v)
    (X : Event V) (hx : Watches a X) (i : Fin 4) (L : List (Fin 4)) :
    q * μ E z q (addArms v a (L ++ [i])) X =
      μ E z q (pins a (L.map fun j => (i,j))) X := by
  rw [μ,μ,mul_sum]
  apply sum_congr rfl
  intro F hF
  have h := branch (v:=v) (F:=F) a i L
    (fun u h => hv _ (mem_powerset.mp hF h)) hn
  have p (j k : Fin 4) := h.paths (a j) (a k)
  simp only [redirect,if_neg (hn _)] at p
  have hw := hx _ _ (p 0 1) (p 2 3)
  simp only [hw,← h.count,pow_succ]
  split <;> ring

end RC.Hub

/- ==== HubStarSum ==== -/

/-! Restore the four real arms at an isolated, unmarked vertex.
The exact sum uses the old graph on the same vertex set, so the empty
arm set retains its isolated vertex without a normalization change. -/
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

variable {V : Type*} [Finite V] [DecidableEq V]

private def starEdges (E : Ed V) (v : V) (a : Quad V) : Ed V :=
  insert s(v,a 0) (insert s(v,a 1) (insert s(v,a 2) (insert s(v,a 3) E)))

lemma arm_term (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v : V) (a : Quad V)
    (hv : ∀ x, s(v,x) ∉ E) (hn : ∀ j, a j ≠ v)
    (X : Event V) (hx : Watches a X) (f : Law → ℝ)
    (hf : ∀ I r, f ((readLaw E z q I (a 0) (a 1) (a 2) (a 3)).scale r) = r * μ E z q I X)
    (i : Fin 4) (L : List (Fin 4)) :
    f (profile q (masses E z q a) (L.map (fun j => (i,j))) 0 1 2 3) =
      q ^ (L.length + 1) * μ E z q (addArms v a (L ++ [i])) X := by
  rw [← profile_law,hf,List.length_map,← collapse E z q v a hv hn X hx,pow_succ,mul_assoc]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem star_sum (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v : V) (a : Quad V)
    (hv : ∀ x, s(v,x) ∉ E) (hn : ∀ j, a j ≠ v) (ha : Function.Injective a)
    (y : Quad ℝ) (hy : ∀ i, z s(v,a i) = q*y i)
    (X : Event V) (hx : Watches a X) (f : Law → ℝ)
    (hf : ∀ I r, f ((readLaw E z q I (a 0) (a 1) (a 2) (a 3)).scale r) = r * μ E z q I X) :
    μ (starEdges E v a) z q ∅ X = sumAt (book q (masses E z q a)) y f := by
  let B := book q (masses E z q a)
  have he (i j : Fin 4) : s(v,a i) = s(v,a j) ↔ i = j := by simp [ha.eq_iff,hn]
  have h₃ : s(v,a 3) ∉ E := hv _
  have h₂ : s(v,a 2) ∉ insert s(v,a 3) E := by simp [he,hv]
  have h₁ : s(v,a 1) ∉ insert s(v,a 2) (insert s(v,a 3) E) := by simp [he,hv]
  have h₀ : s(v,a 0) ∉ insert s(v,a 1) (insert s(v,a 2) (insert s(v,a 3) E)) := by
    simp [he,hv]
  have seed₀ : f (B 0) = μ E z q ∅ X := by
    change f (w00 q (masses E z q a)) = _
    rw [← row_w00,← profile_law,hf]
    simp [pins]
  have si (i : Fin 4) : q * μ E z q (insert s(v,a i) ∅) X = μ E z q ∅ X := by
    simpa only [List.nil_append,addArms,List.map_nil,pins] using collapse E z q v a hv hn X hx i []
  have bridge := arm_term E z q v a hv hn X hx f hf
  have i3 : f (B 3) = q^2 * μ E z q (insert s(v,a 1) (insert s(v,a 0) ∅)) X := by
    have h := bridge 0 [1]
    change f (w03 q (masses E z q a)) = _
    rw [← row_w03]
    exact h
  have i5 : f (B 5) = q^2 * μ E z q (insert s(v,a 2) (insert s(v,a 0) ∅)) X := by
    have h := bridge 0 [2]
    change f (w05 q (masses E z q a)) = _
    rw [← row_w05]
    exact h
  have i6 : f (B 6) = q^2 * μ E z q (insert s(v,a 2) (insert s(v,a 1) ∅)) X := by
    have h := bridge 1 [2]
    change f (w06 q (masses E z q a)) = _
    rw [← row_w06]
    exact h
  have i7 : f (B 7) = q^3 * μ E z q (insert s(v,a 2) (insert s(v,a 1) (insert s(v,a 0) ∅))) X := by
    have h := bridge 0 [1,2]
    change f (w07 q (masses E z q a)) = _
    rw [← row_w07]
    have hid : addArms v a ([1,2] ++ [0]) = (insert s(v,a 2) (insert s(v,a 1) (insert s(v,a 0) ∅))) := by
      ext e; simp only [List.cons_append,List.nil_append,addArms,mem_insert]; tauto
    rw [hid] at h
    exact h
  have i9 : f (B 9) = q^2 * μ E z q (insert s(v,a 3) (insert s(v,a 0) ∅)) X := by
    have h := bridge 0 [3]
    change f (w09 q (masses E z q a)) = _
    rw [← row_w09]
    exact h
  have i10 : f (B 10) = q^2 * μ E z q (insert s(v,a 3) (insert s(v,a 1) ∅)) X := by
    have h := bridge 1 [3]
    change f (w10 q (masses E z q a)) = _
    rw [← row_w10]
    exact h
  have i11 : f (B 11) = q^3 * μ E z q (insert s(v,a 3) (insert s(v,a 1) (insert s(v,a 0) ∅))) X := by
    have h := bridge 0 [1,3]
    change f (w11 q (masses E z q a)) = _
    rw [← row_w11]
    have hid : addArms v a ([1,3] ++ [0]) = (insert s(v,a 3) (insert s(v,a 1) (insert s(v,a 0) ∅))) := by
      ext e; simp only [List.cons_append,List.nil_append,addArms,mem_insert]; tauto
    rw [hid] at h
    exact h
  have i12 : f (B 12) = q^2 * μ E z q (insert s(v,a 3) (insert s(v,a 2) ∅)) X := by
    have h := bridge 2 [3]
    change f (w12 q (masses E z q a)) = _
    rw [← row_w12]
    exact h
  have i13 : f (B 13) = q^3 * μ E z q (insert s(v,a 3) (insert s(v,a 2) (insert s(v,a 0) ∅))) X := by
    have h := bridge 0 [2,3]
    change f (w13 q (masses E z q a)) = _
    rw [← row_w13]
    have hid : addArms v a ([2,3] ++ [0]) = (insert s(v,a 3) (insert s(v,a 2) (insert s(v,a 0) ∅))) := by
      ext e; simp only [List.cons_append,List.nil_append,addArms,mem_insert]; tauto
    rw [hid] at h
    exact h
  have i14 : f (B 14) = q^3 * μ E z q (insert s(v,a 3) (insert s(v,a 2) (insert s(v,a 1) ∅))) X := by
    have h := bridge 1 [2,3]
    change f (w14 q (masses E z q a)) = _
    rw [← row_w14]
    have hid : addArms v a ([2,3] ++ [1]) = (insert s(v,a 3) (insert s(v,a 2) (insert s(v,a 1) ∅))) := by
      ext e; simp only [List.cons_append,List.nil_append,addArms,mem_insert]; tauto
    rw [hid] at h
    exact h
  have i15 : f (B 15) = q^4 * μ E z q (insert s(v,a 3) (insert s(v,a 2) (insert s(v,a 1) (insert s(v,a 0) ∅)))) X := by
    have h := bridge 0 [1,2,3]
    change f (w15 q (masses E z q a)) = _
    rw [← row_w15]
    have hid : addArms v a ([1,2,3] ++ [0]) = (insert s(v,a 3) (insert s(v,a 2) (insert s(v,a 1) (insert s(v,a 0) ∅)))) := by
      ext e; simp only [List.cons_append,List.nil_append,addArms,mem_insert]; tauto
    rw [hid] at h
    exact h
  change _ = sumAt B y f
  simp only [starEdges,mass_insert _ _ _ _ _ h₀,mass_insert _ _ _ _ _ h₁,
    mass_insert _ _ _ _ _ h₂,mass_insert _ _ _ _ _ h₃,hy,sumAt,seed₀,
    i3,i5,i6,i7,i9,i10,i11,i12,i13,i14,i15]
  linear_combination (y 0) * si 0 + (y 1) * si 1 + (y 2) * si 2 + (y 3) * si 3

end RC.Hub

/- ==== HubExtension ==== -/

/-! Four-arm extension with unrestricted old graph and positive q. -/

open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

section
variable {V : Type*} [Finite V] [DecidableEq V]

private def baseLaw (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) :=
  readLaw E z q ∅ (a 0) (a 1) (a 2) (a 3)

lemma read_base (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) :
    (baseLaw E z q a).cov = (w00 q (masses E z q a)).cov := by
  rw [← row_w00,← profile_law,Law.scale_cov]
  simp only [List.length_nil,pow_zero,one_pow,one_mul,pins,baseLaw]

theorem eligible_graph (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ E, 0 ≤ z e) (h : 0 ≤ (baseLaw E z q a).cov) :
    Eligible q (masses E z q a) := by
  rw [read_base] at h
  exact ⟨hq,hq',masses_nn _ _ _ hq hz _,sep_positive _ _ _ hq hz a ha,
    graph_admissible E z q hq hq' hz a h⟩

theorem star_identity (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v : V) (a : Quad V)
    (hv : ∀ x, s(v,x) ∉ E) (hn : ∀ j, a j ≠ v) (ha : Function.Injective a)
    (y : Quad ℝ) (hy : ∀ i, z s(v,a i) = q*y i) :
    (baseLaw (starEdges E v a) z q a).cov = numerator (book q (masses E z q a)) y := by
  let f (P : Prop → Prop → Prop) := fun A : Ed V => P (CE (a 0) (a 1) A) (CE (a 2) (a 3) A)
  have hw (P : Prop → Prop → Prop) : Watches a (f P) :=
    fun _ _ he hf => iff_of_eq (congrArg₂ P (propext he) (propext hf))
  have hh := star_sum E z q v a hv hn ha y hy
  have hD := hh _ (hw fun x y => ¬x ∧ ¬y) Law.D (fun _ _ => rfl)
  have hU := hh _ (hw fun x y => x ∧ ¬y) Law.U (fun _ _ => rfl)
  have hV := hh _ (hw fun x y => ¬x ∧ y) Law.V (fun _ _ => rfl)
  have hW := hh _ (hw And) Law.W (fun _ _ => rfl)
  rw [numerator,← hD,← hU,← hV,← hW]
  rfl

theorem star3_extension (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v : V) (a : Quad V)
    (hv : ∀ x, s(v, a 0) = s(v, a 0) → s(v, x) ∉ E) (hn : ∀ j, a j ≠ v) (ha : Function.Injective a)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ starEdges E v a, 0 ≤ z e)
    (hmiss : ∃ i : Fin 4, z s(v, a i) = 0)
    (h : 0 ≤ (baseLaw E z q a).cov) :
    0 ≤ (baseLaw (starEdges E v a) z q a).cov := by
  let y : Quad ℝ := fun i => z s(v, a i) / q
  have hy (i : Fin 4) : z s(v, a i) = q * y i := (mul_div_cancel₀ _ hq.ne').symm
  have he : E ⊆ starEdges E v a := fun e hh => by simp [starEdges, hh]
  have h₀ := eligible_graph E z q a ha hq hq' (fun e hh => hz e (he hh)) h
  rw [star_identity E z q v a (fun x => hv x rfl) hn ha y hy]
  apply arm_nonneg3 h₀
  · intro i
    have hi : s(v, a i) ∈ starEdges E v a := by fin_cases i <;> simp [starEdges]
    exact div_nonneg (hz _ hi) hq.le
  · obtain ⟨i, hi⟩ := hmiss
    exact ⟨i, by simp [y, hi]⟩

lemma hide_edges (E K : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) (h : E ⊆ K) :
    baseLaw K (fun e => if e ∈ E then z e else 0) q a = baseLaw E z q a := by
  have hh (X : Event V) :
      μ K (fun e => if e ∈ E then z e else 0) q ∅ X = μ E z q ∅ X := by
    refine Eq.trans (sum_subset (powerset_mono.mpr h) ?_).symm ?_
    · intro A _ hm
      obtain ⟨e, he, hx⟩ := not_subset.mp (mt mem_powerset.mpr hm)
      rw [prod_eq_zero he (if_neg hx), mul_zero]
    · refine sum_congr rfl fun A hA => ?_
      congr 1
      exact prod_congr rfl (fun i hi => if_pos (mem_powerset.mp hA hi))
  simp only [baseLaw, readLaw, hh]

lemma change_weights (E : Ed V) (z z' : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (h : ∀ e ∈ E, z e = z' e) : baseLaw E z q a = baseLaw E z' q a := by
  have he (X : Event V) : μ E z q ∅ X = μ E z' q ∅ X := by
    refine sum_congr rfl fun A hA => ?_
    congr 1
    exact prod_congr rfl (fun i hi => h _ (mem_powerset.mp hA hi))
  simp only [baseLaw, readLaw, he]

theorem star3_between {E K : Ed V} (z : Sym2 V → ℝ) (q : ℝ) (v : V) (a : Quad V)
    (hv : ∀ x, s(v, x) ∉ E) (hn : ∀ j, a j ≠ v) (ha : Function.Injective a)
    (he : E ⊆ K) (hk : K ⊆ starEdges E v a)
    (hmiss : ∃ i : Fin 4, s(v, a i) ∉ K)
    (hq : 0 < q) (hq' : q < 1) (hz : ∀ e ∈ K, 0 ≤ z e)
    (h : 0 ≤ (baseLaw E z q a).cov) : 0 ≤ (baseLaw K z q a).cov := by
  let z' := fun e => if e ∈ K then z e else 0
  rw [← hide_edges K _ z q a hk]
  apply star3_extension E z' q v a (fun x _ => hv x) hn ha hq hq'
  · intro e _
    unfold z'
    split
    · exact hz _ ‹_›
    · exact le_rfl
  · obtain ⟨i, hi⟩ := hmiss
    exact ⟨i, if_neg hi⟩
  · rwa [change_weights E z' z q a (fun e hi => if_pos (he hi))]

end

section
variable {V : Type*} [Fintype V]

theorem graph_iff (G : SimpleGraph V) (q : ℝ) (z : Sym2 V → ℝ) (a : Quad V) :
    CorrelationInequality G q z (a 0) (a 1) (a 2) (a 3) ↔
    0 ≤ (baseLaw G.edgeFinset z q a).cov := by
  rw [read_base, old_sign]

end
end RC.Hub

/- ==== HubCoreReduction ==== -/

/-!
An arbitrary number of centers attached to any subsets of the marks,
with no requirement that the subset be proper. The earlier R2
correlation_restore_stars assumes a missing arm for each center.
-/
open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

variable {V : Type*}

private def Unmarked (a : Quad V) (x : V) := ∀ i, a i ≠ x
private def Center (E : Ed V) (a : Quad V) (v : V) :=
  Unmarked a v ∧ ∀ x, s(v,x) ∈ E → ∃ i, a i = x

private def NoCenter (E : Ed V) (a : Quad V) : Prop :=
  ∀ v, Unmarked a v → ∀ u, s(v,u) ∈ E → ∃ x, s(v,x) ∈ E ∧ Unmarked a x

private def drop (E : Ed V) (W : Finset V) := E.filter fun e => ∀ v ∈ W, v ∉ e
private def trim (E : Ed V) (v : V) := E.filter fun e => v ∉ e

lemma trimmed (E : Ed V) (v x : V) : s(v,x) ∉ trim E v := by simp [trim]
lemma trim_sub (E : Ed V) (v : V) : trim E v ⊆ E := filter_subset _ _

lemma subset_star {E : Ed V} {a : Quad V} {v : V} (h : Center E a v) :
    E ⊆ starEdges (trim E v) v a := by
  have hi (u : V) (he : s(v,u) ∈ E) : s(v,u) ∈ starEdges (trim E v) v a := by
    obtain ⟨i,rfl⟩ := h.2 u he
    fin_cases i <;> simp [starEdges]
  intro e he
  by_cases hv : v ∈ e
  · induction e using Sym2.ind with
    | _ x y =>
      rcases Sym2.mem_iff.mp hv with h|h
      · subst x
        exact hi _ he
      · subst y
        rw [Sym2.eq_swap] at he ⊢
        exact hi _ he
  have h' : e ∈ trim E v := mem_filter.mpr ⟨he,hv⟩
  simp [starEdges,h']

end RC.Hub

/- ==== HubStrongCore ==== -/

/-!
Strengthen the four-arm core equivalence at fixed q ∈ (0, 1).
1. Adding any edge between two of the four marks (same pair or cross pair)
   preserves nonnegative covariance, using HubFaces.ag and HubFaces.cg for
   cross pairs and a direct identity for same-pair edges.
2. Suppressing unmarked vertices of degree 1 or 2 (merging parallel edges
   with positive effective weights) preserves the covariance sign.
Consequently, the four-point conjecture is equivalent to its restriction to
graphs where {a,b,c,d} is an independent set and every nonisolated unmarked
vertex has degree at least 3 and at least one unmarked neighbor.
-/

open Finset
namespace RC.Hub
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub.Base

section Algebraic

lemma cov_add_scale (x y : Law) (c : ℝ) :
    (⟨x.D + c * y.D, x.U + c * y.U, x.V + c * y.V, x.W + c * y.W, 0⟩ : Law).cov =
      x.cov + c * phi x y + c ^ 2 * y.cov := by
  unfold Law.cov phi
  ring

lemma phi_w00_w03 (q : ℝ) (z : ℕ → ℝ) :
    phi (w00 q z) (w03 q z) =
      q * (w00 q z).cov + ((w00 q z).D + (w00 q z).V) * (w00 q z).J := by
  unfold phi Law.cov w00 w03
  ring

lemma cov_w03 (q : ℝ) (z : ℕ → ℝ) : (w03 q z).cov = 0 := by
  unfold Law.cov w03
  ring

end Algebraic

section GraphOps
variable {V : Type*} [Finite V]

omit [Finite V] in
lemma watches_of_unmarked (a : Quad V) (v : V) (hv : Unmarked a v) :
    ∀ u, ∀ (U W : Ed V), (∀ x y, CE x y U ↔ CE (redirect v u x) (redirect v u y) W) →
      (CE (a 0) (a 1) U ↔ CE (a 0) (a 1) W) ∧ (CE (a 2) (a 3) U ↔ CE (a 2) (a 3) W) := by
  intro u U W hp
  have r (i : Fin 4) : redirect v u (a i) = a i := by unfold redirect; exact if_neg (hv i)
  constructor
  · simpa only [r] using hp (a 0) (a 1)
  · simpa only [r] using hp (a 2) (a 3)

lemma readLaw_insert_pin (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (i j : Fin 4) (he : s(a i, a j) ∉ E) (hq : 0 < q) :
    let x := w00 q (masses E z q a)
    let y := profile q (masses E z q a) [(i, j)] 0 1 2 3
    let c := z s(a i, a j) / q
    (baseLaw (insert s(a i, a j) E) z q a).cov =
      x.cov + c * phi x y + c ^ 2 * y.cov := by
  intro x y c
  have hx : readLaw E z q ∅ (a 0) (a 1) (a 2) (a 3) = x := by
    change readLaw E z q (pins a []) (a 0) (a 1) (a 2) (a 3) = w00 q (masses E z q a)
    have h := profile_law E z q a [] 0 1 2 3
    simp only [List.length_nil, pow_zero] at h
    rw [row_w00] at h
    rw [← h]
    apply law_ext <;> simp [Law.scale]
  have hy : readLaw E z q (pins a [(i, j)]) (a 0) (a 1) (a 2) (a 3) = y.scale q⁻¹ := by
    have h : (readLaw E z q (pins a [(i, j)]) (a 0) (a 1) (a 2) (a 3)).scale q = y := by
      simpa only [List.length_singleton, pow_one, y] using profile_law E z q a [(i, j)] 0 1 2 3
    rw [← h]
    apply law_ext <;> simp [Law.scale, inv_mul_cancel_left₀ hq.ne']
  have hpins : pins a [(i, j)] = insert s(a i, a j) ∅ := rfl
  have hm (X : Event V) :
      μ (insert s(a i, a j) E) z q ∅ X =
        μ E z q ∅ X + c * (q * μ E z q (pins a [(i, j)]) X) := by
    rw [mass_insert E z q ∅ X he, hpins]
    dsimp only [c]
    rw [← mul_assoc, div_mul_cancel₀ _ hq.ne']
  have heq :
      baseLaw (insert s(a i, a j) E) z q a =
        ⟨x.D + c * y.D, x.U + c * y.U, x.V + c * y.V, x.W + c * y.W,
         (baseLaw (insert s(a i, a j) E) z q a).J⟩ := by
    have hyD : q * (readLaw E z q (pins a [(i, j)]) (a 0) (a 1) (a 2) (a 3)).D = y.D := by
      rw [hy]; simp [Law.scale, mul_inv_cancel_left₀ hq.ne']
    have hyU : q * (readLaw E z q (pins a [(i, j)]) (a 0) (a 1) (a 2) (a 3)).U = y.U := by
      rw [hy]; simp [Law.scale, mul_inv_cancel_left₀ hq.ne']
    have hyV : q * (readLaw E z q (pins a [(i, j)]) (a 0) (a 1) (a 2) (a 3)).V = y.V := by
      rw [hy]; simp [Law.scale, mul_inv_cancel_left₀ hq.ne']
    have hyW : q * (readLaw E z q (pins a [(i, j)]) (a 0) (a 1) (a 2) (a 3)).W = y.W := by
      rw [hy]; simp [Law.scale, mul_inv_cancel_left₀ hq.ne']
    have hD : (baseLaw (insert s(a i, a j) E) z q a).D = x.D + c * y.D := by
      rw [← congrArg Law.D hx, ← hyD]; simpa only [baseLaw, readLaw] using hm _
    have hU : (baseLaw (insert s(a i, a j) E) z q a).U = x.U + c * y.U := by
      rw [← congrArg Law.U hx, ← hyU]; simpa only [baseLaw, readLaw] using hm _
    have hV : (baseLaw (insert s(a i, a j) E) z q a).V = x.V + c * y.V := by
      rw [← congrArg Law.V hx, ← hyV]; simpa only [baseLaw, readLaw] using hm _
    have hW : (baseLaw (insert s(a i, a j) E) z q a).W = x.W + c * y.W := by
      rw [← congrArg Law.W hx, ← hyW]; simpa only [baseLaw, readLaw] using hm _
    exact law_ext hD hU hV hW rfl
  rw [heq]
  have hcov :
      (⟨x.D + c * y.D, x.U + c * y.U, x.V + c * y.V, x.W + c * y.W,
        (baseLaw (insert s(a i, a j) E) z q a).J⟩ : Law).cov =
      (⟨x.D + c * y.D, x.U + c * y.U, x.V + c * y.V, x.W + c * y.W, 0⟩ : Law).cov := rfl
  rw [hcov, cov_add_scale]

theorem mark_edge_same_01 (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (hq : 0 < q) (hz : ∀ e ∈ insert s(a 0, a 1) E, 0 ≤ z e)
    (he : s(a 0, a 1) ∉ E) (h : 0 ≤ (baseLaw E z q a).cov) :
    0 ≤ (baseLaw (insert s(a 0, a 1) E) z q a).cov := by
  rw [readLaw_insert_pin E z q a 0 1 he hq, row_w03, cov_w03, phi_w00_w03]
  have hm := masses_nn E z q hq (fun e hi => hz e (mem_insert_of_mem hi)) a
  have hc : 0 ≤ z s(a 0, a 1) / q := div_nonneg (hz _ (mem_insert_self _ _)) hq.le
  rw [read_base] at h
  have hDV : 0 ≤ (w00 q (masses E z q a)).D + (w00 q (masses E z q a)).V := by
    simp only [w00]
    have := hm 5; have := hm 6; have := hm 7; have := hm 8; have := hm 9
    have := hm 10; have := hm 11; have := hm 12; have := hm 13; have := hm 14
    linarith
  have hJ : 0 ≤ (w00 q (masses E z q a)).J := by
    simp only [w00]; linarith [hm 6, hm 8]
  have hphi : 0 ≤ q * (w00 q (masses E z q a)).cov +
      ((w00 q (masses E z q a)).D + (w00 q (masses E z q a)).V) * (w00 q (masses E z q a)).J :=
    add_nonneg (mul_nonneg hq.le h) (mul_nonneg hDV hJ)
  have hmul : 0 ≤ z s(a 0, a 1) / q *
      (q * (w00 q (masses E z q a)).cov +
        ((w00 q (masses E z q a)).D + (w00 q (masses E z q a)).V) * (w00 q (masses E z q a)).J) :=
    mul_nonneg hc hphi
  linarith

theorem mark_edge_cross_02 (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ e ∈ insert s(a 0, a 2) E, 0 ≤ z e)
    (he : s(a 0, a 2) ∉ E) (h : 0 ≤ (baseLaw E z q a).cov) :
    0 ≤ (baseLaw (insert s(a 0, a 2) E) z q a).cov := by
  rw [readLaw_insert_pin E z q a 0 2 he hq, row_w05]
  have hel := eligible_graph E z q a ha hq hq' (fun e hi => hz e (mem_insert_of_mem hi)) h
  have hf := faces hel
  have hc : 0 ≤ z s(a 0, a 2) / q := div_nonneg (hz _ (mem_insert_self _ _)) hq.le
  exact add_nonneg (add_nonneg hf.ca (mul_nonneg hc hf.ag)) (mul_nonneg (sq_nonneg _) hf.cg)

lemma baseLaw_cov_swap01 (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) :
    (baseLaw E z q ![a 1, a 0, a 2, a 3]).cov = (baseLaw E z q a).cov := by
  have he (x y : V) : CE x y = CE y x :=
    funext fun F => propext ⟨fun h => h.symm, fun h => h.symm⟩
  simp [baseLaw, readLaw, Law.cov, he]

lemma baseLaw_cov_swap23 (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) :
    (baseLaw E z q ![a 0, a 1, a 3, a 2]).cov = (baseLaw E z q a).cov := by
  have he (x y : V) : CE x y = CE y x :=
    funext fun F => propext ⟨fun h => h.symm, fun h => h.symm⟩
  simp [baseLaw, readLaw, Law.cov, he]

lemma baseLaw_cov_swapPairs (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V) :
    (baseLaw E z q ![a 2, a 3, a 0, a 1]).cov = (baseLaw E z q a).cov := by
  have h : (baseLaw E z q ![a 2, a 3, a 0, a 1]) = (baseLaw E z q a).turn := by
    simp only [baseLaw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact (readLaw_turn E z q ∅ (a 0) (a 1) (a 2) (a 3)).symm
  rw [h]
  unfold Law.cov Law.turn
  ring

theorem mark_edge_any (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (a : Quad V)
    (ha : Function.Injective a) (hq : 0 < q) (hq' : q < 1)
    (i j : Fin 4) (hij : i ≠ j)
    (hz : ∀ e ∈ insert s(a i, a j) E, 0 ≤ z e)
    (he : s(a i, a j) ∉ E) (h : 0 ≤ (baseLaw E z q a).cov) :
    0 ≤ (baseLaw (insert s(a i, a j) E) z q a).cov := by
  have inj_perm (p : Fin 4 → Fin 4) (hp : Function.Injective p) :
      Function.Injective (fun k => a (p k)) := ha.comp hp
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact mark_edge_same_01 E z q a hq hz he h
  · exact mark_edge_cross_02 E z q a ha hq hq' hz he h
  · let a' : Quad V := ![a 0, a 1, a 3, a 2]
    have ha' : Function.Injective a' := by
      intro x y; fin_cases x <;> fin_cases y <;> simp [a', ha.eq_iff]
    have hz' : ∀ e ∈ insert s(a' 0, a' 2) E, 0 ≤ z e := by simpa [a'] using hz
    have he' : s(a' 0, a' 2) ∉ E := by simpa [a'] using he
    have h' : 0 ≤ (baseLaw E z q a').cov := by simpa [a', baseLaw_cov_swap23] using h
    have res := mark_edge_cross_02 E z q a' ha' hq hq' hz' he' h'
    simpa [a', baseLaw_cov_swap23] using res
  · rw [Sym2.eq_swap] at hz he ⊢
    exact mark_edge_same_01 E z q a hq hz he h
  · exact absurd rfl hij
  · let a' : Quad V := ![a 1, a 0, a 2, a 3]
    have ha' : Function.Injective a' := by
      intro x y; fin_cases x <;> fin_cases y <;> simp [a', ha.eq_iff]
    have hz' : ∀ e ∈ insert s(a' 0, a' 2) E, 0 ≤ z e := by simpa [a'] using hz
    have he' : s(a' 0, a' 2) ∉ E := by simpa [a'] using he
    have h' : 0 ≤ (baseLaw E z q a').cov := by simpa [a', baseLaw_cov_swap01] using h
    have res := mark_edge_cross_02 E z q a' ha' hq hq' hz' he' h'
    simpa [a', baseLaw_cov_swap01] using res
  · let a' : Quad V := ![a 1, a 0, a 3, a 2]
    have ha' : Function.Injective a' := by
      intro x y; fin_cases x <;> fin_cases y <;> simp [a', ha.eq_iff]
    have hsw (K : Ed V) : (baseLaw K z q a').cov = (baseLaw K z q a).cov := by
      have : a' = ![![a 1, a 0, a 2, a 3] 0, ![a 1, a 0, a 2, a 3] 1,
                      ![a 1, a 0, a 2, a 3] 3, ![a 1, a 0, a 2, a 3] 2] := by
        funext k; fin_cases k <;> rfl
      rw [this, baseLaw_cov_swap23, baseLaw_cov_swap01]
    have hz' : ∀ e ∈ insert s(a' 0, a' 2) E, 0 ≤ z e := by simpa [a'] using hz
    have he' : s(a' 0, a' 2) ∉ E := by simpa [a'] using he
    have res := mark_edge_cross_02 E z q a' ha' hq hq' hz' he' (by rwa [hsw])
    rwa [hsw] at res
  · rw [Sym2.eq_swap] at hz he ⊢
    exact mark_edge_cross_02 E z q a ha hq hq' hz he h
  · rw [Sym2.eq_swap] at hz he ⊢
    let a' : Quad V := ![a 1, a 0, a 2, a 3]
    have ha' : Function.Injective a' := by
      intro x y; fin_cases x <;> fin_cases y <;> simp [a', ha.eq_iff]
    have hz' : ∀ e ∈ insert s(a' 0, a' 2) E, 0 ≤ z e := by simpa [a'] using hz
    have he' : s(a' 0, a' 2) ∉ E := by simpa [a'] using he
    have h' : 0 ≤ (baseLaw E z q a').cov := by simpa [a', baseLaw_cov_swap01] using h
    have res := mark_edge_cross_02 E z q a' ha' hq hq' hz' he' h'
    simpa [a', baseLaw_cov_swap01] using res
  · exact absurd rfl hij
  · let a' : Quad V := ![a 2, a 3, a 0, a 1]
    have hz' : ∀ e ∈ insert s(a' 0, a' 1) E, 0 ≤ z e := by simpa [a'] using hz
    have he' : s(a' 0, a' 1) ∉ E := by simpa [a'] using he
    have h' : 0 ≤ (baseLaw E z q a').cov := by simpa [a', baseLaw_cov_swapPairs] using h
    have res := mark_edge_same_01 E z q a' hq hz' he' h'
    simpa [a', baseLaw_cov_swapPairs] using res
  · rw [Sym2.eq_swap] at hz he ⊢
    let a' : Quad V := ![a 0, a 1, a 3, a 2]
    have ha' : Function.Injective a' := by
      intro x y; fin_cases x <;> fin_cases y <;> simp [a', ha.eq_iff]
    have hz' : ∀ e ∈ insert s(a' 0, a' 2) E, 0 ≤ z e := by simpa [a'] using hz
    have he' : s(a' 0, a' 2) ∉ E := by simpa [a'] using he
    have h' : 0 ≤ (baseLaw E z q a').cov := by simpa [a', baseLaw_cov_swap23] using h
    have res := mark_edge_cross_02 E z q a' ha' hq hq' hz' he' h'
    simpa [a', baseLaw_cov_swap23] using res
  · rw [Sym2.eq_swap] at hz he ⊢
    let a' : Quad V := ![a 1, a 0, a 3, a 2]
    have ha' : Function.Injective a' := by
      intro x y; fin_cases x <;> fin_cases y <;> simp [a', ha.eq_iff]
    have hsw (K : Ed V) : (baseLaw K z q a').cov = (baseLaw K z q a).cov := by
      have : a' = ![![a 1, a 0, a 2, a 3] 0, ![a 1, a 0, a 2, a 3] 1,
                      ![a 1, a 0, a 2, a 3] 3, ![a 1, a 0, a 2, a 3] 2] := by
        funext k; fin_cases k <;> rfl
      rw [this, baseLaw_cov_swap23, baseLaw_cov_swap01]
    have hz' : ∀ e ∈ insert s(a' 0, a' 2) E, 0 ≤ z e := by simpa [a'] using hz
    have he' : s(a' 0, a' 2) ∉ E := by simpa [a'] using he
    have res := mark_edge_cross_02 E z q a' ha' hq hq' hz' he' (by rwa [hsw])
    rwa [hsw] at res
  · rw [Sym2.eq_swap] at hz he ⊢
    let a' : Quad V := ![a 2, a 3, a 0, a 1]
    have hz' : ∀ e ∈ insert s(a' 0, a' 1) E, 0 ≤ z e := by simpa [a'] using hz
    have he' : s(a' 0, a' 1) ∉ E := by simpa [a'] using he
    have h' : 0 ≤ (baseLaw E z q a').cov := by simpa [a', baseLaw_cov_swapPairs] using h
    have res := mark_edge_same_01 E z q a' hq hz' he' h'
    simpa [a', baseLaw_cov_swapPairs] using res
  · exact absurd rfl hij

lemma μ_pendant (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v u : V) (a : Quad V)
    (hv : ∀ x, s(v, x) ∉ E) (hvu : v ≠ u) (ha : Unmarked a v)
    (X : Event V) (hx : Watches a X) :
    q * μ (insert s(v, u) E) z q ∅ X = (q + z s(v, u)) * μ E z q ∅ X := by
  rw [mass_insert E z q ∅ X (hv u), mul_add, add_mul]
  congr 1
  rw [show q * (z s(v, u) * μ E z q (insert s(v, u) ∅) X) =
        z s(v, u) * (q * μ E z q (insert s(v, u) ∅) X) by ring]
  congr 1
  simp only [μ, empty_union, insert_union, mul_sum]
  refine sum_congr rfl fun F hF => ?_
  have hs := first_arm (fun x h => hv x (mem_powerset.mp hF h)) hvu
  have hw := watches_of_unmarked a v ha u _ _ hs.paths
  rw [hx _ _ hw.1 hw.2]
  simp only [← hs.count, pow_succ]
  split <;> ring

lemma μ_series_step (F : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v u w : V) (a : Quad V)
    (hv : ∀ x, s(v, x) ∉ F) (hvu : v ≠ u) (hvw : v ≠ w) (_huw : u ≠ w) (ha : Unmarked a v)
    (X : Event V) (hx : Watches a X) :
    let z₁ := z s(v, u)
    let z₂ := z s(v, w)
    let w0 := (if X F then q ^ CC F else 0) * ∏ e ∈ F, z e
    let w1 := (if X (insert s(u, w) F) then q ^ CC (insert s(u, w) F) else 0) * ∏ e ∈ F, z e
    q * (w0 +
      z₁ * ((if X (insert s(v, u) F) then q ^ CC (insert s(v, u) F) else 0) * ∏ e ∈ F, z e) +
      z₂ * ((if X (insert s(v, w) F) then q ^ CC (insert s(v, w) F) else 0) * ∏ e ∈ F, z e) +
      z₁ * z₂ * ((if X (insert s(v, u) (insert s(v, w) F))
                  then q ^ CC (insert s(v, u) (insert s(v, w) F)) else 0) * ∏ e ∈ F, z e)) =
    (q + z₁ + z₂) * w0 + z₁ * z₂ * w1 := by
  intro z₁ z₂ w0 w1
  have hs1 := first_arm hv hvu
  have hw1 := watches_of_unmarked a v ha u _ _ hs1.paths
  have hs2 := first_arm hv hvw
  have hw2 := watches_of_unmarked a v ha w _ _ hs2.paths
  have hs3 := hs2.arm u hvu.symm
  have hw3 := watches_of_unmarked a v ha w _ _ hs3.paths
  have hc1 : CC F = CC (insert s(v, u) F) + 1 := hs1.count.symm
  have hc2 : CC (insert s(v, w) F) = CC (insert s(v, u) F) := by
    have := hs1.count; have := hs2.count; omega
  have hc3 : CC (insert s(u, w) F) = CC (insert s(v, u) (insert s(v, w) F)) + 1 := by
    simpa only [Sym2.eq_swap (a := w) (b := u)] using hs3.count.symm
  rw [hx _ _ hw1.1 hw1.2, hx _ _ hw2.1 hw2.2, hx _ _ hw3.1 hw3.2, Sym2.eq_swap (a := w) (b := u)]
  simp only [w0, w1, hc1, hc2, hc3, pow_succ]
  split_ifs <;> ring

lemma μ_series (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v u w : V) (a : Quad V)
    (hv : ∀ x, s(v, x) ∉ E) (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) (ha : Unmarked a v)
    (X : Event V) (hx : Watches a X) (hq : 0 < q) (hz₁ : 0 ≤ z s(v, u)) (hz₂ : 0 ≤ z s(v, w)) :
    let z₁ := z s(v, u)
    let z₂ := z s(v, w)
    let z' := z₁ * z₂ / (q + z₁ + z₂)
    let z'' := fun e =>
      if e = s(u, w) then (if s(u, w) ∈ E then z e + z' + z e * z' else z') else z e
    q * μ (insert s(v, u) (insert s(v, w) E)) z q ∅ X =
      (q + z₁ + z₂) * μ (insert s(u, w) E) z'' q ∅ X := by
  intro z₁ z₂ z' z''
  have hden : 0 < q + z₁ + z₂ := by linarith
  have hz' : (q + z₁ + z₂) * z' = z₁ * z₂ := by dsimp only [z']; exact mul_div_cancel₀ _ hden.ne'
  have hne : s(v, u) ≠ s(v, w) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
    · exact huw h
    · exact hvw h
  have hv1 : s(v, u) ∉ insert s(v, w) E := by simp [hne, hv]
  have hv2 : s(v, w) ∉ E := hv w
  have expand_lhs :
      μ (insert s(v, u) (insert s(v, w) E)) z q ∅ X =
        ∑ F ∈ E.powerset,
          (((if X F then q ^ CC F else 0) * ∏ e ∈ F, z e) +
           z₁ * ((if X (insert s(v, u) F) then q ^ CC (insert s(v, u) F) else 0) * ∏ e ∈ F, z e) +
           z₂ * ((if X (insert s(v, w) F) then q ^ CC (insert s(v, w) F) else 0) * ∏ e ∈ F, z e) +
           z₁ * z₂ * ((if X (insert s(v, u) (insert s(v, w) F))
                       then q ^ CC (insert s(v, u) (insert s(v, w) F)) else 0) * ∏ e ∈ F, z e)) := by
    rw [mass_insert _ z q ∅ X hv1, mass_insert E z q ∅ X hv2,
        mass_insert E z q (insert s(v, u) ∅) X hv2]
    simp only [μ, empty_union, insert_union, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun F _ => ?_
    rw [insert_comm s(v, w) s(v, u)]
    ring
  rw [expand_lhs, mul_sum]
  by_cases huwE : s(u, w) ∈ E
  · let E₀ := E.erase s(u, w)
    have hE₀ : s(u, w) ∉ E₀ := notMem_erase _ _
    have hEeq : insert s(u, w) E₀ = E := insert_erase huwE
    have hrhs_eq : insert s(u, w) E = insert s(u, w) E₀ := by rw [insert_eq_of_mem huwE, hEeq]
    have hpow : E.powerset = E₀.powerset ∪ E₀.powerset.image (insert s(u, w)) := by
      conv_lhs => rw [← hEeq]
      exact Finset.powerset_insert E₀ s(u, w)
    have hdisj : Disjoint E₀.powerset (E₀.powerset.image (insert s(u, w))) := by
      rw [disjoint_left]
      intro A hA hB
      obtain ⟨B, _, rfl⟩ := mem_image.mp hB
      exact hE₀ (mem_powerset.mp hA (mem_insert_self _ _))
    have hinj : Set.InjOn (insert s(u, w)) (E₀.powerset : Set (Ed V)) := by
      intro A hA B hB hab
      have hA' : s(u, w) ∉ A := fun h => hE₀ (mem_powerset.mp hA h)
      have hB' : s(u, w) ∉ B := fun h => hE₀ (mem_powerset.mp hB h)
      ext e
      have he := congrArg (fun S => e ∈ S) hab
      simp only [mem_insert] at he
      by_cases heq : e = s(u, w)
      · subst heq; exact iff_of_false hA' hB'
      · simpa [heq] using he
    rw [hrhs_eq, hpow, sum_union hdisj, sum_image hinj]
    have hlhs1 : ∑ F ∈ E₀.powerset, q *
          (((if X F then q ^ CC F else 0) * ∏ e ∈ F, z e) +
           z₁ * ((if X (insert s(v, u) F) then q ^ CC (insert s(v, u) F) else 0) * ∏ e ∈ F, z e) +
           z₂ * ((if X (insert s(v, w) F) then q ^ CC (insert s(v, w) F) else 0) * ∏ e ∈ F, z e) +
           z₁ * z₂ * ((if X (insert s(v, u) (insert s(v, w) F))
                       then q ^ CC (insert s(v, u) (insert s(v, w) F)) else 0) * ∏ e ∈ F, z e)) =
        ∑ F ∈ E₀.powerset,
          ((q + z₁ + z₂) * ((if X F then q ^ CC F else 0) * ∏ e ∈ F, z e) +
           z₁ * z₂ * ((if X (insert s(u, w) F) then q ^ CC (insert s(u, w) F) else 0) * ∏ e ∈ F, z e)) :=
      sum_congr rfl fun F hF =>
        μ_series_step F z q v u w a
          (fun x h => hv x (by rw [← hEeq]; exact mem_insert_of_mem (mem_powerset.mp hF h)))
          hvu hvw huw ha X hx
    have hlhs2 : ∑ F ∈ E₀.powerset, q *
          (((if X (insert s(u, w) F) then q ^ CC (insert s(u, w) F) else 0) * ∏ e ∈ insert s(u, w) F, z e) +
           z₁ * ((if X (insert s(v, u) (insert s(u, w) F)) then q ^ CC (insert s(v, u) (insert s(u, w) F)) else 0) * ∏ e ∈ insert s(u, w) F, z e) +
           z₂ * ((if X (insert s(v, w) (insert s(u, w) F)) then q ^ CC (insert s(v, w) (insert s(u, w) F)) else 0) * ∏ e ∈ insert s(u, w) F, z e) +
           z₁ * z₂ * ((if X (insert s(v, u) (insert s(v, w) (insert s(u, w) F)))
                       then q ^ CC (insert s(v, u) (insert s(v, w) (insert s(u, w) F))) else 0) * ∏ e ∈ insert s(u, w) F, z e)) =
        ∑ F ∈ E₀.powerset,
          ((q + z₁ + z₂) * ((if X (insert s(u, w) F) then q ^ CC (insert s(u, w) F) else 0) * ∏ e ∈ insert s(u, w) F, z e) +
           z₁ * z₂ * ((if X (insert s(u, w) F) then q ^ CC (insert s(u, w) F) else 0) * ∏ e ∈ insert s(u, w) F, z e)) :=
      sum_congr rfl fun F hF => by
        have hstep := μ_series_step (insert s(u, w) F) z q v u w a
          (fun x h => by
            rcases mem_insert.mp h with h | h
            · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hvu rfl
              · exact hvw rfl
            · exact hv x (by rw [← hEeq]; exact mem_insert_of_mem (mem_powerset.mp hF h)))
          hvu hvw huw ha X hx
        simpa only [insert_idem] using hstep
    rw [hlhs1, hlhs2]
    have hrhs_expand :
        μ (insert s(u, w) E₀) z'' q ∅ X =
          ∑ F ∈ E₀.powerset,
            (((if X F then q ^ CC F else 0) * ∏ e ∈ F, z e) +
             (z s(u, w) + z' + z s(u, w) * z') *
               ((if X (insert s(u, w) F) then q ^ CC (insert s(u, w) F) else 0) * ∏ e ∈ F, z e)) := by
      rw [mass_insert E₀ z'' q ∅ X hE₀]
      simp only [μ, empty_union, insert_union, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun F hF => ?_
      have hprod : ∏ e ∈ F, z'' e = ∏ e ∈ F, z e :=
        prod_congr rfl fun e he => by
          unfold z''; rw [if_neg (show e ≠ s(u, w) from fun heq => hE₀ (heq ▸ mem_powerset.mp hF he))]
      have hz_at : z'' s(u, w) = z s(u, w) + z' + z s(u, w) * z' := by
        simp [z'', huwE]
      rw [hprod, hz_at]
    rw [hrhs_expand, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun F hF => ?_
    have hnot : s(u, w) ∉ F := fun h => hE₀ (mem_powerset.mp hF h)
    rw [prod_insert hnot]
    linear_combination -((z s(u, w) + 1) *
      ((if X (insert s(u, w) F) then q ^ CC (insert s(u, w) F) else 0) * ∏ e ∈ F, z e)) * hz'
  · rw [show ∑ F ∈ E.powerset, _ = ∑ F ∈ E.powerset,
          ((q + z₁ + z₂) * ((if X F then q ^ CC F else 0) * ∏ e ∈ F, z e) +
           z₁ * z₂ * ((if X (insert s(u, w) F) then q ^ CC (insert s(u, w) F) else 0) * ∏ e ∈ F, z e)) from
        sum_congr rfl fun F hF =>
          μ_series_step F z q v u w a (fun x h => hv x (mem_powerset.mp hF h)) hvu hvw huw ha X hx]
    rw [mass_insert E z'' q ∅ X huwE]
    simp only [μ, empty_union, insert_union, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun F hF => ?_
    have hprod : ∏ e ∈ F, z'' e = ∏ e ∈ F, z e :=
      prod_congr rfl fun e he => by
        unfold z''; rw [if_neg (show e ≠ s(u, w) from fun heq => huwE (heq ▸ mem_powerset.mp hF he))]
    have hz_at : z'' s(u, w) = z' := by simp [z'', huwE]
    rw [hprod, hz_at]
    linear_combination -((if X (insert s(u, w) F) then q ^ CC (insert s(u, w) F) else 0) * ∏ e ∈ F, z e) * hz'

theorem series_between (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v u w : V) (a : Quad V)
    (hv : ∀ x, s(v, x) ∉ E) (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) (ha : Unmarked a v)
    (hq : 0 < q) (hz₁ : 0 ≤ z s(v, u)) (hz₂ : 0 ≤ z s(v, w)) :
    let z₁ := z s(v, u)
    let z₂ := z s(v, w)
    let z' := z₁ * z₂ / (q + z₁ + z₂)
    let z'' := fun e =>
      if e = s(u, w) then (if s(u, w) ∈ E then z e + z' + z e * z' else z') else z e
    0 ≤ (baseLaw (insert s(u, w) E) z'' q a).cov →
    0 ≤ (baseLaw (insert s(v, u) (insert s(v, w) E)) z q a).cov := by
  intro z₁ z₂ z' z'' h
  have hsc : ∀ (X : Event V), Watches a X →
      μ (insert s(v, u) (insert s(v, w) E)) z q ∅ X =
        ((q + z₁ + z₂) / q) * μ (insert s(u, w) E) z'' q ∅ X := by
    intro X hx
    apply mul_left_cancel₀ hq.ne'
    rw [μ_series E z q v u w a hv hvu hvw huw ha X hx hq hz₁ hz₂]
    dsimp only [z₁, z₂, z'']
    rw [← mul_assoc, mul_div_cancel₀ _ hq.ne']
  have hcov : (baseLaw (insert s(v, u) (insert s(v, w) E)) z q a).cov =
      ((q + z₁ + z₂) / q) ^ 2 * (baseLaw (insert s(u, w) E) z'' q a).cov := by
    let f (P : Prop → Prop → Prop) := fun A : Ed V => P (CE (a 0) (a 1) A) (CE (a 2) (a 3) A)
    have hw (P : Prop → Prop → Prop) : Watches a (f P) :=
      fun _ _ he hf => iff_of_eq (congrArg₂ P (propext he) (propext hf))
    unfold Law.cov baseLaw readLaw
    dsimp only
    rw [hsc _ (hw fun x y => ¬x ∧ ¬y), hsc _ (hw fun x y => x ∧ ¬y),
        hsc _ (hw fun x y => ¬x ∧ y), hsc _ (hw And)]
    ring
  rw [hcov]
  exact mul_nonneg (sq_nonneg _) h

lemma deg1_cov (E : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (v u : V) (a : Quad V)
    (hv : ∀ x, s(v, x) ∉ E) (hvu : v ≠ u) (ha : Unmarked a v)
    (hq : 0 < q) (h : 0 ≤ (baseLaw E z q a).cov) :
    0 ≤ (baseLaw (insert s(v, u) E) z q a).cov := by
  have hsc (X : Event V) (hx : Watches a X) :
      μ (insert s(v, u) E) z q ∅ X = ((q + z s(v, u)) / q) * μ E z q ∅ X := by
    apply mul_left_cancel₀ hq.ne'
    rw [μ_pendant E z q v u a hv hvu ha X hx]
    rw [← mul_assoc, mul_div_cancel₀ _ hq.ne']
  have hcov : (baseLaw (insert s(v, u) E) z q a).cov =
      ((q + z s(v, u)) / q) ^ 2 * (baseLaw E z q a).cov := by
    let f (P : Prop → Prop → Prop) := fun A : Ed V => P (CE (a 0) (a 1) A) (CE (a 2) (a 3) A)
    have hw (P : Prop → Prop → Prop) : Watches a (f P) :=
      fun _ _ he hf => iff_of_eq (congrArg₂ P (propext he) (propext hf))
    unfold Law.cov baseLaw readLaw
    dsimp only
    rw [hsc _ (hw fun x y => ¬x ∧ ¬y), hsc _ (hw fun x y => x ∧ ¬y),
        hsc _ (hw fun x y => ¬x ∧ y), hsc _ (hw And)]
    ring
  rw [hcov]
  exact mul_nonneg (sq_nonneg _) h

private def NoMarkEdges (E : Ed V) (a : Quad V) : Prop :=
  ∀ i j : Fin 4, s(a i, a j) ∉ E

private def UnmarkedDeg3 (E : Ed V) (a : Quad V) : Prop :=
  ∀ v, Unmarked a v → (∃ u, s(v, u) ∈ E) →
    ∃ u₁ u₂ u₃, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      s(v, u₁) ∈ E ∧ s(v, u₂) ∈ E ∧ s(v, u₃) ∈ E

private def StrongCore (E : Ed V) (a : Quad V) : Prop :=
  NoCenter E a ∧ NoMarkEdges E a ∧ UnmarkedDeg3 E a

omit [Finite V] in
lemma not_diag_of_loopless (K : Ed V) (hl : ∀ x, s(x, x) ∉ K) {x y : V} (h : s(x, y) ∈ K) :
    x ≠ y := fun he => hl x (he ▸ h)

omit [Finite V] in
lemma insert_trim_pair (K : Ed V) (v u w : V)
    (h1 : s(v, u) ∈ K) (h2 : s(v, w) ∈ K)
    (ht : ∀ x, s(v, x) ∈ K → x = u ∨ x = w) :
    K = insert s(v, u) (insert s(v, w) (trim K v)) := by
  ext e
  constructor
  · intro he
    by_cases hv : v ∈ e
    · induction e using Sym2.ind with
      | _ x y =>
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · rcases ht y he with rfl | rfl
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_insert_self _ _)
        · rw [Sym2.eq_swap] at he
          rcases ht x he with rfl | rfl <;> simp [Sym2.eq_swap]
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨he, hv⟩))
  · intro he
    rcases mem_insert.mp he with rfl | he
    · exact h1
    · rcases mem_insert.mp he with rfl | he
      · exact h2
      · exact (mem_filter.mp he).1

omit [Finite V] in
lemma insert_trim_one (K : Ed V) (v u : V) (h1 : s(v, u) ∈ K)
    (ht : ∀ x, s(v, x) ∈ K → x = u) :
    K = insert s(v, u) (trim K v) := by
  ext e
  constructor
  · intro he
    by_cases hv : v ∈ e
    · induction e using Sym2.ind with
      | _ x y =>
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · rw [ht y he]; exact mem_insert_self _ _
        · rw [Sym2.eq_swap] at he ⊢; rw [ht x he]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨he, hv⟩)
  · intro he
    rcases mem_insert.mp he with rfl | he
    · exact h1
    · exact (mem_filter.mp he).1

end GraphOps
end RC.Hub
end
end BundledCore

section R1H2R1Closing
open Finset SimpleGraph
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming componentCount → CC, connectivityEvent → CE
open RC.Hub
open RC.Hub.Base

private lemma map_cycle_len {α : Type*} {G₁ G₂ : SimpleGraph α}
    (f : ∀ x y, G₁.Adj x y → G₂.Adj x y)
    (hcyc : ∀ (u : α) (p : G₂.Walk u u), p.IsCycle → p.length = 3)
    (u : α) (p : G₁.Walk u u) (hp : p.IsCycle) : p.length = 3 := by
  let hom : G₁ →g G₂ := ⟨id, fun {x y} hxy => f x y hxy⟩
  simpa using hcyc u (p.map hom) (hp.map fun _ _ h => h)

private lemma corr_of_no_nontri_ab {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℝ) (z : Sym2 (Fin n) → ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hz : ∀ e ∈ G.edgeSet, 0 < z e)
    (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcyc : ∀ (u : {w : {v : Fin n // v ≠ b} // w.1 ≠ c ∧ w.1 ≠ d})
      (p : ({
        Adj := fun (x y : {w : {v : Fin n // v ≠ b} // w.1 ≠ c ∧ w.1 ≠ d}) =>
          x ≠ y ∧ ∃ u v : Fin n, G.Adj u v ∧
            (if u = b then a else u) = x.1.1 ∧ (if v = b then a else v) = y.1.1
        symm := ⟨fun _ _ ⟨h, u, v, huv, hu, hv⟩ => ⟨h.symm, v, u, huv.symm, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ } : SimpleGraph _).Walk u u),
      p.IsCycle → p.length = 3) :
    CorrelationInequality G q z a b c d := by
  have h := OMA.R_random_cluster_connectivity_positive_correlation_R1.RC05.Yb.Yi
    G q z hq0 hq1 hz a b c d hab hac had hbc hbd hcd
  apply h
  refine map_cycle_len (fun x y hxy => ?_) hcyc
  rcases hxy with ⟨hne, u1, v1, huv, hu, hv⟩
  refine ⟨fun h => hne (congrArg Subtype.val h), u1, v1, huv, ?_, ?_⟩
  · have hu' : (if h : u1 = b then (⟨a, hab⟩ : {v // v ≠ b}) else ⟨u1, h⟩).1 = x.1.1 :=
      congrArg Subtype.val hu
    by_cases h1 : u1 = b <;> simpa [h1] using hu'
  · have hv' : (if h : v1 = b then (⟨a, hab⟩ : {v // v ≠ b}) else ⟨v1, h⟩).1 = y.1.1 :=
      congrArg Subtype.val hv
    by_cases h1 : v1 = b <;> simpa [h1] using hv'

private lemma corr_swap_pairs {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℝ) (z : Sym2 (Fin n) → ℝ)
    (a b c d : Fin n) (h : CorrelationInequality G q z c d a b) :
    CorrelationInequality G q z a b c d := by
  unfold CorrelationInequality at h ⊢
  rw [mul_comm] at h
  have heq : partitionSum G q z (fun A => CE c d A ∧ CE a b A) =
      partitionSum G q z (fun A => CE a b A ∧ CE c d A) := by
    unfold partitionSum
    refine sum_congr ?_ (fun _ _ => rfl)
    ext A; simp only [mem_filter, and_comm]
  rw [heq] at h
  exact h

private lemma cc_disjoint_split {V : Type*} [Finite V]
    {P Q : Finset (Sym2 V)} (S : V → Prop)
    (hP : ∀ x y, s(x, y) ∈ P → S x ∧ S y)
    (hQ : ∀ x y, s(x, y) ∈ Q → ¬ S x ∧ ¬ S y) :
    CC P + CC Q = Nat.card V + CC (P ∪ Q) ∧
    (∀ x y, S x → S y → (CE x y (P ∪ Q) ↔ CE x y P)) ∧
    (∀ x y, ¬ S x → ¬ S y → (CE x y (P ∪ Q) ↔ CE x y Q)) := by
  have hS_inv : ∀ {x y}, CE x y (P ∪ Q) → (S x ↔ S y) := fun {x y} h =>
    iff_of_eq (walk_const S (fun u v huv => by
      rcases mem_union.mp huv with hp | hq
      · exact propext ⟨fun _ => (hP u v hp).2, fun _ => (hP u v hp).1⟩
      · exact propext ⟨fun hx => ((hQ u v hq).1 hx).elim, fun hy => ((hQ u v hq).2 hy).elim⟩) h)
  have hwalkP : ∀ {u w : V}, (spanningGraph (P ∪ Q)).Walk u w → S u → CE u w P := by
    intro u w p
    induction p with
    | nil => intro _; exact SimpleGraph.Reachable.rfl
    | @cons u v w huv p ih =>
      intro hu
      obtain ⟨hmem, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).mp huv
      have hmemP : s(u, v) ∈ P := by
        rcases mem_union.mp hmem with hp | hq
        · exact hp
        · exact ((hQ u v hq).1 hu).elim
      have hv : S v := (hP u v hmemP).2
      exact (SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨hmemP, hne⟩)).trans (ih hv)
  have hwalkQ : ∀ {u w : V}, (spanningGraph (P ∪ Q)).Walk u w → ¬ S u → CE u w Q := by
    intro u w p
    induction p with
    | nil => intro _; exact SimpleGraph.Reachable.rfl
    | @cons u v w huv p ih =>
      intro hu
      obtain ⟨hmem, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).mp huv
      have hmemQ : s(u, v) ∈ Q := by
        rcases mem_union.mp hmem with hp | hq
        · exact (hu (hP u v hp).1).elim
        · exact hq
      have hv : ¬ S v := (hQ u v hmemQ).2
      exact (SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨hmemQ, hne⟩)).trans (ih hv)
  have hP_ce (x y : V) : CE x y P ↔ (S x ∧ S y ∧ CE x y (P ∪ Q)) ∨ (¬ S x ∧ x = y) := by
    constructor
    · intro h
      by_cases hx : S x
      · have hy := (hS_inv (inc_conn subset_union_left h)).mp hx
        exact Or.inl ⟨hx, hy, inc_conn subset_union_left h⟩
      · refine Or.inr ⟨hx, ?_⟩
        have heq := walk_const (fun v => if S v then x else v) (fun u v huv => by
          simp [(hP u v huv).1, (hP u v huv).2]) h
        have hy : ¬ S y := fun hy => hx ((hS_inv (inc_conn subset_union_left h)).mpr hy)
        simpa [hx, hy] using heq
    · rintro (⟨hx, _, ⟨p⟩⟩ | ⟨_, rfl⟩)
      · exact hwalkP p hx
      · exact SimpleGraph.Reachable.rfl
  have hQ_ce (x y : V) : CE x y Q ↔ (¬ S x ∧ ¬ S y ∧ CE x y (P ∪ Q)) ∨ (S x ∧ x = y) := by
    constructor
    · intro h
      by_cases hx : ¬ S x
      · have hy : ¬ S y := fun hy => hx ((hS_inv (inc_conn subset_union_right h)).mpr hy)
        exact Or.inl ⟨hx, hy, inc_conn subset_union_right h⟩
      · push Not at hx
        refine Or.inr ⟨hx, ?_⟩
        have heq := walk_const (fun v => if ¬ S v then x else v) (fun u v huv => by
          simp [(hQ u v huv).1, (hQ u v huv).2]) h
        have hy : S y := (hS_inv (inc_conn subset_union_right h)).mp hx
        simpa [hx, hy] using heq
    · rintro (⟨hx, _, ⟨p⟩⟩ | ⟨_, rfl⟩)
      · exact hwalkQ p hx
      · exact SimpleGraph.Reachable.rfl
  let C := (spanningGraph (P ∪ Q)).ConnectedComponent
  let mk : V → C := (spanningGraph (P ∪ Q)).connectedComponentMk
  let : Finite C := Finite.of_surjective _ (components_onto (P ∪ Q))
  let : Fintype C := Fintype.ofFinite C
  let : Fintype V := Fintype.ofFinite V
  let CS := {c : C // ∃ v, mk v = c ∧ S v}
  let CN := {c : C // ∃ v, mk v = c ∧ ¬ S v}
  have hmkS (v : V) : (∃ u, mk u = mk v ∧ S u) ↔ S v :=
    ⟨fun ⟨u, hu, hsu⟩ => (hS_inv (SimpleGraph.ConnectedComponent.exact hu)).mp hsu,
     fun hv => ⟨v, rfl, hv⟩⟩
  have hmkN (v : V) : (∃ u, mk u = mk v ∧ ¬ S u) ↔ ¬ S v :=
    ⟨fun ⟨u, hu, hsu⟩ => fun hv => hsu ((hS_inv (SimpleGraph.ConnectedComponent.exact hu)).mpr hv),
     fun hv => ⟨v, rfl, hv⟩⟩
  let fP : V → CS ⊕ {v : V // ¬ S v} := fun v =>
    if hv : S v then Sum.inl ⟨mk v, v, rfl, hv⟩ else Sum.inr ⟨v, hv⟩
  have hcP : CC P = Nat.card CS + Nat.card {v : V // ¬ S v} := by
    rw [← Nat.card_sum]
    refine count_class P fP ?_ (fun x y => ?_)
    · rintro (⟨c, v, rfl, hv⟩ | ⟨v, hv⟩)
      · exact ⟨v, by simp [fP, hv]⟩
      · exact ⟨v, by simp [fP, hv]⟩
    · rw [hP_ce]
      by_cases hx : S x <;> by_cases hy : S y
      · simp [fP, hx, hy, CS, mk, connectivityEvent]; exact ⟨SimpleGraph.ConnectedComponent.exact, SimpleGraph.ConnectedComponent.sound⟩
      · simp [fP, hx, hy]
      · simp [fP, hx, hy]; rintro rfl; exact hx hy
      · simp [fP, hx, hy]
  let fQ : V → {v : V // S v} ⊕ CN := fun v =>
    if hv : S v then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨mk v, v, rfl, hv⟩
  have hcQ : CC Q = Nat.card {v : V // S v} + Nat.card CN := by
    rw [← Nat.card_sum]
    refine count_class Q fQ ?_ (fun x y => ?_)
    · rintro (⟨v, hv⟩ | ⟨c, v, rfl, hv⟩)
      · exact ⟨v, by simp [fQ, hv]⟩
      · exact ⟨v, by simp [fQ, hv]⟩
    · rw [hQ_ce]
      by_cases hx : S x <;> by_cases hy : S y
      · simp [fQ, hx, hy]
      · simp [fQ, hx, hy]; rintro rfl; exact hy hx
      · simp [fQ, hx, hy]
      · simp [fQ, hx, hy, CN, mk, connectivityEvent]; exact ⟨SimpleGraph.ConnectedComponent.exact, SimpleGraph.ConnectedComponent.sound⟩
  have hsumV : Nat.card {v : V // S v} + Nat.card {v : V // ¬ S v} = Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl]
    exact Nat.add_sub_of_le (Fintype.card_subtype_le _)
  have hsumC : Nat.card CS + Nat.card CN = CC (P ∪ Q) := by
    have hdisj : ∀ c : C, (∃ v, mk v = c ∧ ¬ S v) ↔ ¬ (∃ v, mk v = c ∧ S v) := fun c => by
      obtain ⟨v, rfl⟩ := components_onto (P ∪ Q) c
      rw [hmkS, hmkN]
    have hCN : Nat.card CN = Nat.card {c : C // ¬ (∃ v, mk v = c ∧ S v)} :=
      Nat.card_congr (Equiv.subtypeEquivRight hdisj)
    rw [hCN, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, componentCount, Nat.card_eq_fintype_card]
    exact Nat.add_sub_of_le (Fintype.card_subtype_le _)
  refine ⟨by omega, fun x y hx hy => ?_, fun x y hx hy => ?_⟩
  · rw [hP_ce]; simp [hx, hy]
  · rw [hQ_ce]; simp [hx, hy]

private lemma cov_zero_of_unreach_ab {V : Type*} [Finite V] (K : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (a : Quad V) (h : ¬ CE (a 0) (a 1) K) : (baseLaw K z q a).cov = 0 := by
  have hU : (baseLaw K z q a).U = 0 := by
    unfold baseLaw readLaw μ
    refine sum_eq_zero fun F hF => ?_
    have hn : ¬ CE (a 0) (a 1) F := fun hc => h (inc_conn (mem_powerset.mp hF) hc)
    simp [hn]
  have hW : (baseLaw K z q a).W = 0 := by
    unfold baseLaw readLaw μ
    refine sum_eq_zero fun F hF => ?_
    have hn : ¬ CE (a 0) (a 1) F := fun hc => h (inc_conn (mem_powerset.mp hF) hc)
    simp [hn]
  unfold Law.cov; rw [hU, hW]; ring

private lemma cov_zero_of_unreach_cd {V : Type*} [Finite V] (K : Ed V) (z : Sym2 V → ℝ) (q : ℝ)
    (a : Quad V) (h : ¬ CE (a 2) (a 3) K) : (baseLaw K z q a).cov = 0 := by
  have hV : (baseLaw K z q a).V = 0 := by
    unfold baseLaw readLaw μ
    refine sum_eq_zero fun F hF => ?_
    have hn : ¬ CE (a 2) (a 3) F := fun hc => h (inc_conn (mem_powerset.mp hF) hc)
    simp [hn]
  have hW : (baseLaw K z q a).W = 0 := by
    unfold baseLaw readLaw μ
    refine sum_eq_zero fun F hF => ?_
    have hn : ¬ CE (a 2) (a 3) F := fun hc => h (inc_conn (mem_powerset.mp hF) hc)
    simp [hn]
  unfold Law.cov; rw [hV, hW]; ring

private lemma μ_disjoint_factor {V : Type*} [Finite V]
    {K₁ K₂ : Ed V} (hd : Disjoint K₁ K₂) (S : V → Prop)
    (hK₁ : ∀ x y, s(x, y) ∈ K₁ → S x ∧ S y)
    (hK₂ : ∀ x y, s(x, y) ∈ K₂ → ¬ S x ∧ ¬ S y)
    (z : Sym2 V → ℝ) (q : ℝ) (X : Event V) (X₁ X₂ : Event V)
    (hX : ∀ A₁ ⊆ K₁, ∀ A₂ ⊆ K₂, X (A₁ ∪ A₂) ↔ X₁ A₁ ∧ X₂ A₂) :
    q ^ Nat.card V * μ (K₁ ∪ K₂) z q ∅ X = μ K₁ z q ∅ X₁ * μ K₂ z q ∅ X₂ := by
  unfold μ
  simp only [empty_union]
  rw [separate_sum hd, mul_sum, sum_mul]
  refine sum_congr rfl fun A₁ hA₁ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun A₂ hA₂ => ?_
  have h1 := mem_powerset.mp hA₁
  have h2 := mem_powerset.mp hA₂
  have hsplit := cc_disjoint_split S (fun x y h => hK₁ x y (h1 h)) (fun x y h => hK₂ x y (h2 h))
  have hdA : Disjoint A₁ A₂ := hd.mono h1 h2
  rw [prod_union hdA, hX A₁ h1 A₂ h2]
  have hpow : q ^ Nat.card V * q ^ CC (A₁ ∪ A₂) = q ^ CC A₁ * q ^ CC A₂ := by
    rw [← pow_add, ← pow_add, ← hsplit.1]
  by_cases h1x : X₁ A₁ <;> by_cases h2x : X₂ A₂
  · simp only [h1x, h2x, and_self, ite_true]
    linear_combination (∏ e ∈ A₁, z e) * (∏ e ∈ A₂, z e) * hpow
  · simp only [h1x, h2x, and_false, ite_true, ite_false]; ring
  · simp only [h1x, h2x, false_and, ite_true, ite_false]; ring
  · simp only [h1x, h2x, and_self, ite_false]; ring

private lemma cov_zero_of_split_comp {V : Type*} [Finite V]
    (K : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (hq : 0 < q) (a : Quad V)
    (hab : CE (a 0) (a 1) K) (hcd : CE (a 2) (a 3) K) (hac : ¬ CE (a 0) (a 2) K) :
    (baseLaw K z q a).cov = 0 := by
  let S : V → Prop := fun v => CE (a 0) v K
  let K₁ := K.filter fun e => ∀ x ∈ e, S x
  let K₂ := K \ K₁
  have hKeq : K₁ ∪ K₂ = K := union_sdiff_of_subset (filter_subset _ _)
  have hd : Disjoint K₁ K₂ := disjoint_sdiff_self_right
  have hK₁ : ∀ x y, s(x, y) ∈ K₁ → S x ∧ S y := fun x y h =>
    ⟨(mem_filter.mp h).2 x (Sym2.mem_mk_left x y), (mem_filter.mp h).2 y (Sym2.mem_mk_right x y)⟩
  have hK₂ : ∀ x y, s(x, y) ∈ K₂ → ¬ S x ∧ ¬ S y := fun x y h => by
    obtain ⟨hmK, hnm⟩ := mem_sdiff.mp h
    have hnx : ¬ S x := fun hx => hnm (mem_filter.mpr ⟨hmK, fun w hw => by
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hx
      · exact hx.trans (mem_conn hmK)⟩)
    exact ⟨hnx, fun hy => hnx (hy.trans (mem_conn hmK).symm)⟩
  have hS0 : S (a 0) := SimpleGraph.Reachable.rfl
  have hS1 : S (a 1) := hab
  have hS2 : ¬ S (a 2) := hac
  have hS3 : ¬ S (a 3) := fun h3 => hac (h3.trans hcd.symm)
  have hfac (P₁ P₂ : Prop → Prop) :
      q ^ Nat.card V * μ K z q ∅ (fun A => P₁ (CE (a 0) (a 1) A) ∧ P₂ (CE (a 2) (a 3) A)) =
      μ K₁ z q ∅ (fun A => P₁ (CE (a 0) (a 1) A)) *
        μ K₂ z q ∅ (fun A => P₂ (CE (a 2) (a 3) A)) := by
    rw [← hKeq]
    refine μ_disjoint_factor hd S hK₁ hK₂ z q _ _ _ fun A₁ h1 A₂ h2 => ?_
    have hsp := cc_disjoint_split S (fun x y h => hK₁ x y (h1 h)) (fun x y h => hK₂ x y (h2 h))
    rw [hsp.2.1 (a 0) (a 1) hS0 hS1, hsp.2.2 (a 2) (a 3) hS2 hS3]
  have hD := hfac Not Not
  have hU := hfac (fun P => P) Not
  have hV := hfac Not (fun P => P)
  have hW := hfac (fun P => P) (fun P => P)
  have hqpow : (q ^ Nat.card V) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero _ hq.ne')
  apply mul_left_cancel₀ hqpow
  rw [mul_zero]
  unfold Law.cov baseLaw readLaw
  dsimp only at hD hU hV hW ⊢
  linear_combination (q ^ Nat.card V * μ K z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A)) * hD
    + (μ K₁ z q ∅ (fun A => ¬ CE (a 0) (a 1) A) * μ K₂ z q ∅ (fun A => ¬ CE (a 2) (a 3) A)) * hW
    - (q ^ Nat.card V * μ K z q ∅ (fun A => ¬ CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A)) * hU
    - (μ K₁ z q ∅ (fun A => CE (a 0) (a 1) A) * μ K₂ z q ∅ (fun A => ¬ CE (a 2) (a 3) A)) * hV

private lemma cov_drop_ext_comp {V : Type*} [Finite V]
    (K : Ed V) (z : Sym2 V → ℝ) (q : ℝ) (hq : 0 < q) (a : Quad V)
    (hab : CE (a 0) (a 1) K) (hcd : CE (a 2) (a 3) K) (hac : CE (a 0) (a 2) K) :
    let K₁ := K.filter fun e => ∀ x ∈ e, CE (a 0) x K
    0 ≤ (baseLaw K₁ z q a).cov → 0 ≤ (baseLaw K z q a).cov := by
  intro K₁ hK₁_nn
  let S : V → Prop := fun v => CE (a 0) v K
  let K₂ := K \ K₁
  have hKeq : K₁ ∪ K₂ = K := union_sdiff_of_subset (filter_subset _ _)
  have hd : Disjoint K₁ K₂ := disjoint_sdiff_self_right
  have hK₁ : ∀ x y, s(x, y) ∈ K₁ → S x ∧ S y := fun x y h =>
    ⟨(mem_filter.mp h).2 x (Sym2.mem_mk_left x y), (mem_filter.mp h).2 y (Sym2.mem_mk_right x y)⟩
  have hK₂ : ∀ x y, s(x, y) ∈ K₂ → ¬ S x ∧ ¬ S y := fun x y h => by
    obtain ⟨hmK, hnm⟩ := mem_sdiff.mp h
    have hnx : ¬ S x := fun hx => hnm (mem_filter.mpr ⟨hmK, fun w hw => by
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hx
      · exact hx.trans (mem_conn hmK)⟩)
    exact ⟨hnx, fun hy => hnx (hy.trans (mem_conn hmK).symm)⟩
  have hS0 : S (a 0) := SimpleGraph.Reachable.rfl
  have hS1 : S (a 1) := hab
  have hS2 : S (a 2) := hac
  have hS3 : S (a 3) := hac.trans hcd
  let Z₂ := μ K₂ z q ∅ (fun _ => True)
  have hfac (P : Prop → Prop → Prop) :
      q ^ Nat.card V * μ K z q ∅ (fun A => P (CE (a 0) (a 1) A) (CE (a 2) (a 3) A)) =
      μ K₁ z q ∅ (fun A => P (CE (a 0) (a 1) A) (CE (a 2) (a 3) A)) * Z₂ := by
    rw [← hKeq]
    refine μ_disjoint_factor hd S hK₁ hK₂ z q _ _ _ fun A₁ h1 A₂ h2 => ?_
    have hsp := cc_disjoint_split S (fun x y h => hK₁ x y (h1 h)) (fun x y h => hK₂ x y (h2 h))
    rw [hsp.2.1 (a 0) (a 1) hS0 hS1, hsp.2.1 (a 2) (a 3) hS2 hS3]
    simp
  have hD := hfac (fun x y => ¬ x ∧ ¬ y)
  have hU := hfac (fun x y => x ∧ ¬ y)
  have hV := hfac (fun x y => ¬ x ∧ y)
  have hW := hfac And
  have hcov : (q ^ Nat.card V) ^ 2 * (baseLaw K z q a).cov = Z₂ ^ 2 * (baseLaw K₁ z q a).cov := by
    unfold Law.cov baseLaw readLaw
    dsimp only at hD hU hV hW ⊢
    linear_combination (q ^ Nat.card V * μ K z q ∅ (fun A => CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A)) * hD
      + (μ K₁ z q ∅ (fun A => ¬ CE (a 0) (a 1) A ∧ ¬ CE (a 2) (a 3) A) * Z₂) * hW
      - (q ^ Nat.card V * μ K z q ∅ (fun A => ¬ CE (a 0) (a 1) A ∧ CE (a 2) (a 3) A)) * hU
      - (μ K₁ z q ∅ (fun A => CE (a 0) (a 1) A ∧ ¬ CE (a 2) (a 3) A) * Z₂) * hV
  have hpos : 0 < (q ^ Nat.card V) ^ 2 := pow_pos (pow_pos hq _) 2
  have hrhs : 0 ≤ (q ^ Nat.card V) ^ 2 * (baseLaw K z q a).cov := by
    rw [hcov]; exact mul_nonneg (sq_nonneg Z₂) hK₁_nn
  exact nonneg_of_mul_nonneg_right hrhs hpos

private def HabAdj {V : Type*} (a : Quad V) (K : Ed V) (x y : V) : Prop :=
  x ≠ y ∧ x ≠ a 1 ∧ x ≠ a 2 ∧ x ≠ a 3 ∧ y ≠ a 1 ∧ y ≠ a 2 ∧ y ≠ a 3 ∧
  ∃ u v : V, s(u, v) ∈ K ∧
    (if u = a 1 then a 0 else u) = x ∧ (if v = a 1 then a 0 else v) = y

private lemma hab_mark_eq_a0 {V : Type*} (a : Quad V) (ha : Function.Injective a)
    {w z : V} (hz2 : z ≠ a 2) (hz3 : z ≠ a 3)
    (hm : ∃ k : Fin 4, a k = w) (hwz : (if w = a 1 then a 0 else w) = z) : z = a 0 := by
  obtain ⟨⟨k, hk⟩, rfl⟩ := hm
  interval_cases k
  · have h01 : a 0 ≠ a 1 := ha.ne (by decide)
    have : (if a 0 = a 1 then a 0 else a 0) = z := hwz
    rw [if_neg h01] at this; exact this.symm
  · have : (if a 1 = a 1 then a 0 else a 1) = z := hwz
    rw [if_pos rfl] at this; exact this.symm
  · have h21 : a 2 ≠ a 1 := ha.ne (by decide)
    have : (if a 2 = a 1 then a 0 else a 2) = z := hwz
    rw [if_neg h21] at this; exact (hz2 this.symm).elim
  · have h31 : a 3 ≠ a 1 := ha.ne (by decide)
    have : (if a 3 = a 1 then a 0 else a 3) = z := hwz
    rw [if_neg h31] at this; exact (hz3 this.symm).elim

private lemma hab_adj_preserve_erase_mark {V : Type*} (a : Quad V) (ha : Function.Injective a)
    {K : Ed V} (i j : Fin 4) {x y : V} (h : HabAdj a K x y) :
    HabAdj a (K.erase s(a i, a j)) x y := by
  obtain ⟨hne, hx1, hx2, hx3, hy1, hy2, hy3, u, v, huv, hux, hvy⟩ := h
  refine ⟨hne, hx1, hx2, hx3, hy1, hy2, hy3, u, v, mem_erase.mpr ⟨?_, huv⟩, hux, hvy⟩
  intro heq
  have hu_mark : ∃ k : Fin 4, a k = u := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨i, rfl⟩
    · exact ⟨j, rfl⟩
  have hv_mark : ∃ k : Fin 4, a k = v := by
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨j, rfl⟩
    · exact ⟨i, rfl⟩
  have hx0 : x = a 0 := hab_mark_eq_a0 a ha hx2 hx3 hu_mark hux
  have hy0 : y = a 0 := hab_mark_eq_a0 a ha hy2 hy3 hv_mark hvy
  exact hne (hx0.trans hy0.symm)

private lemma hab_tri_preserve_trim_deg1 {V : Type*} (a : Quad V)
    {K : Ed V} (t : V) (ht : Unmarked a t) (u₀ : V) (hone : ∀ w, s(t, w) ∈ K → w = u₀)
    {x y w : V} (hxy : HabAdj a K x y) (hyw : HabAdj a K y w) (hxw : HabAdj a K x w) :
    HabAdj a (trim K t) x y ∧ HabAdj a (trim K t) y w ∧ HabAdj a (trim K t) x w := by
  have hnot (p q r : V) (hpq : HabAdj a K p q) (hpr : HabAdj a K p r) (hqr : HabAdj a K q r) :
      p ≠ t := by
    rintro rfl
    obtain ⟨_, _, _, _, _, _, _, u₁, v₁, huv₁, hu₁, hv₁⟩ := hpq
    obtain ⟨_, _, _, _, _, _, _, u₂, v₂, huv₂, hu₂, hv₂⟩ := hpr
    have hu₁p : u₁ = p := by
      by_cases hb : u₁ = a 1
      · subst hb; simp only [ite_true] at hu₁; exact (ht 0 hu₁).elim
      · simpa [hb] using hu₁
    have hu₂p : u₂ = p := by
      by_cases hb : u₂ = a 1
      · subst hb; simp only [ite_true] at hu₂; exact (ht 0 hu₂).elim
      · simpa [hb] using hu₂
    subst hu₁p hu₂p
    have h1 := hone v₁ huv₁
    have h2 := hone v₂ huv₂
    subst h1 h2
    exact hqr.1 (hv₁.symm.trans hv₂)
  have hxt : x ≠ t := hnot x y w hxy hxw hyw
  have hyt : y ≠ t := hnot y x w ⟨hxy.1.symm, hxy.2.2.2.2.1, hxy.2.2.2.2.2.1, hxy.2.2.2.2.2.2.1,
    hxy.2.1, hxy.2.2.1, hxy.2.2.2.1, let ⟨u, v, huv, hu, hv⟩ := hxy.2.2.2.2.2.2.2; ⟨v, u, Sym2.eq_swap ▸ huv, hv, hu⟩⟩ hyw hxw
  have hwt : w ≠ t := hnot w x y ⟨hxw.1.symm, hxw.2.2.2.2.1, hxw.2.2.2.2.2.1, hxw.2.2.2.2.2.2.1,
    hxw.2.1, hxw.2.2.1, hxw.2.2.2.1, let ⟨u, v, huv, hu, hv⟩ := hxw.2.2.2.2.2.2.2; ⟨v, u, Sym2.eq_swap ▸ huv, hv, hu⟩⟩
    ⟨hyw.1.symm, hyw.2.2.2.2.1, hyw.2.2.2.2.2.1, hyw.2.2.2.2.2.2.1,
    hyw.2.1, hyw.2.2.1, hyw.2.2.2.1, let ⟨u, v, huv, hu, hv⟩ := hyw.2.2.2.2.2.2.2; ⟨v, u, Sym2.eq_swap ▸ huv, hv, hu⟩⟩ hxy
  have lift (p q : V) (hp : p ≠ t) (hq : q ≠ t) (hpq : HabAdj a K p q) : HabAdj a (trim K t) p q := by
    obtain ⟨hne, hp1, hp2, hp3, hq1, hq2, hq3, u, v, huv, hup, hvq⟩ := hpq
    refine ⟨hne, hp1, hp2, hp3, hq1, hq2, hq3, u, v, mem_filter.mpr ⟨huv, fun hmem => ?_⟩, hup, hvq⟩
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · have ht1 : t ≠ a 1 := (ht 1).symm
      rw [if_neg ht1] at hup; exact hp hup.symm
    · have ht1 : t ≠ a 1 := (ht 1).symm
      rw [if_neg ht1] at hvq; exact hq hvq.symm
  exact ⟨lift x y hxt hyt hxy, lift y w hyt hwt hyw, lift x w hxt hwt hxw⟩

private lemma hab_tri_preserve_trim_center {V : Type*} (a : Quad V) (ha : Function.Injective a)
    {K : Ed V} (t : V) (hs : Center K a t)
    {x y w : V} (hxy : HabAdj a K x y) (hyw : HabAdj a K y w) (hxw : HabAdj a K x w) :
    HabAdj a (trim K t) x y ∧ HabAdj a (trim K t) y w ∧ HabAdj a (trim K t) x w := by
  have hnot (p q r : V) (hpq : HabAdj a K p q) (hpr : HabAdj a K p r) (hqr : HabAdj a K q r) :
      p ≠ t := by
    rintro rfl
    obtain ⟨_, _, _, _, hq1, hq2, hq3, u₁, v₁, huv₁, hu₁, hv₁⟩ := hpq
    obtain ⟨_, _, _, _, hr1, hr2, hr3, u₂, v₂, huv₂, hu₂, hv₂⟩ := hpr
    have hu₁p : u₁ = p := by
      by_cases hb : u₁ = a 1
      · subst hb; simp only [ite_true] at hu₁; exact (hs.1 0 hu₁).elim
      · simpa [hb] using hu₁
    have hu₂p : u₂ = p := by
      by_cases hb : u₂ = a 1
      · subst hb; simp only [ite_true] at hu₂; exact (hs.1 0 hu₂).elim
      · simpa [hb] using hu₂
    subst hu₁p hu₂p
    have hq0 : q = a 0 := hab_mark_eq_a0 a ha hq2 hq3 (hs.2 v₁ huv₁) hv₁
    have hr0 : r = a 0 := hab_mark_eq_a0 a ha hr2 hr3 (hs.2 v₂ huv₂) hv₂
    exact hqr.1 (hq0.trans hr0.symm)
  have hxt : x ≠ t := hnot x y w hxy hxw hyw
  have hyt : y ≠ t := hnot y x w ⟨hxy.1.symm, hxy.2.2.2.2.1, hxy.2.2.2.2.2.1, hxy.2.2.2.2.2.2.1,
    hxy.2.1, hxy.2.2.1, hxy.2.2.2.1, let ⟨u, v, huv, hu, hv⟩ := hxy.2.2.2.2.2.2.2; ⟨v, u, Sym2.eq_swap ▸ huv, hv, hu⟩⟩ hyw hxw
  have hwt : w ≠ t := hnot w x y ⟨hxw.1.symm, hxw.2.2.2.2.1, hxw.2.2.2.2.2.1, hxw.2.2.2.2.2.2.1,
    hxw.2.1, hxw.2.2.1, hxw.2.2.2.1, let ⟨u, v, huv, hu, hv⟩ := hxw.2.2.2.2.2.2.2; ⟨v, u, Sym2.eq_swap ▸ huv, hv, hu⟩⟩
    ⟨hyw.1.symm, hyw.2.2.2.2.1, hyw.2.2.2.2.2.1, hyw.2.2.2.2.2.2.1,
    hyw.2.1, hyw.2.2.1, hyw.2.2.2.1, let ⟨u, v, huv, hu, hv⟩ := hyw.2.2.2.2.2.2.2; ⟨v, u, Sym2.eq_swap ▸ huv, hv, hu⟩⟩ hxy
  have lift (p q : V) (hp : p ≠ t) (hq : q ≠ t) (hpq : HabAdj a K p q) : HabAdj a (trim K t) p q := by
    obtain ⟨hne, hp1, hp2, hp3, hq1, hq2, hq3, u, v, huv, hup, hvq⟩ := hpq
    refine ⟨hne, hp1, hp2, hp3, hq1, hq2, hq3, u, v, mem_filter.mpr ⟨huv, fun hmem => ?_⟩, hup, hvq⟩
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · rw [if_neg (hs.1 1).symm] at hup; exact hp hup.symm
    · rw [if_neg (hs.1 1).symm] at hvq; exact hq hvq.symm
  exact ⟨lift x y hxt hyt hxy, lift y w hyt hwt hyw, lift x w hxt hwt hxw⟩

private lemma sub_tri_core_descend {V : Type*} [Finite V] (a : Quad V) (ha : Function.Injective a)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (m : ℕ) : ∀ (K : Ed V) (z : Sym2 V → ℝ),
    K.card = m → (∀ x, s(x, x) ∉ K) → (∀ e ∈ K, 0 < z e) →
    (∃ x y w, HabAdj a K x y ∧ HabAdj a K y w ∧ HabAdj a K x w) →
    ¬ 0 ≤ (baseLaw K z q a).cov →
    ∃ (L : Ed V),
      L ⊆ K ∧ (∀ x, s(x, x) ∉ L) ∧ (∀ e ∈ L, 0 < z e) ∧
      (∃ x y w, HabAdj a L x y ∧ HabAdj a L y w ∧ HabAdj a L x w) ∧
      NoMarkEdges L a ∧
      (∀ v, Unmarked a v → (∃ u, s(v, u) ∈ L) → (∀ i : Fin 4, s(v, a i) ∈ L) ∨ ∃ x, s(v, x) ∈ L ∧ Unmarked a x) ∧
      (∀ v, Unmarked a v → ∀ u, s(v, u) ∈ L → ∃ w, w ≠ u ∧ s(v, w) ∈ L) ∧
      CE (a 0) (a 1) L ∧ CE (a 2) (a 3) L ∧ CE (a 0) (a 2) L ∧
      ¬ 0 ≤ (baseLaw L z q a).cov := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro K z hm hl hz htri hb
    -- 1. Eliminate any edge between marks (preserves every triangle in Hab!)
    by_cases hme : NoMarkEdges K a
    swap
    · unfold NoMarkEdges at hme; push Not at hme
      obtain ⟨i, j, hij⟩ := hme
      have hij' : i ≠ j := fun h => hl (a i) (h ▸ hij)
      let K' := K.erase s(a i, a j)
      have hKeq : insert s(a i, a j) K' = K := insert_erase hij
      have hlt : K'.card < m := hm ▸ card_erase_lt_of_mem hij
      have hn : ¬ 0 ≤ (baseLaw K' z q a).cov := fun hc => hb (hKeq ▸
        mark_edge_any K' z q a ha hq hq' i j hij' (fun e he => (hz e (hKeq ▸ he)).le)
          (notMem_erase _ _) hc)
      obtain ⟨x, y, w, hxy, hyw, hxw⟩ := htri
      have htri' : ∃ x y w, HabAdj a K' x y ∧ HabAdj a K' y w ∧ HabAdj a K' x w :=
        ⟨x, y, w, hab_adj_preserve_erase_mark a ha i j hxy,
          hab_adj_preserve_erase_mark a ha i j hyw,
          hab_adj_preserve_erase_mark a ha i j hxw⟩
      obtain ⟨L, hsub, rest⟩ := ih K'.card hlt K' z rfl
        (fun x hx => hl x (erase_subset _ _ hx)) (fun e he => hz e (erase_subset _ _ he)) htri' hn
      exact ⟨L, hsub.trans (erase_subset _ _), rest⟩
    -- 2. Eliminate any proper-subset (<=3-arm) unmarked center (preserves every triangle in Hab!)
    by_cases hnc : ∀ v, Unmarked a v → (∃ u, s(v, u) ∈ K) →
        (∀ i : Fin 4, s(v, a i) ∈ K) ∨ ∃ x, s(v, x) ∈ K ∧ Unmarked a x
    swap
    · push Not at hnc
      obtain ⟨v, hv, ⟨u, hu⟩, hmiss, hh⟩ := hnc
      have hs : Center K a v := ⟨hv, fun x hx => by
        have := hh x hx; unfold Unmarked at this; push Not at this; exact this⟩
      have hk : trim K v ⊂ K := (Finset.ssubset_iff_of_subset (trim_sub K v)).mpr
        ⟨_, hu, trimmed K v u⟩
      have hn : ¬ 0 ≤ (baseLaw (trim K v) z q a).cov :=
        mt (star3_between z q v a (trimmed K v) hv ha hk.1 (subset_star hs) hmiss hq hq'
          (fun e he => (hz e he).le)) hb
      obtain ⟨x, y, w, hxy, hyw, hxw⟩ := htri
      have htri' : ∃ x y w, HabAdj a (trim K v) x y ∧ HabAdj a (trim K v) y w ∧ HabAdj a (trim K v) x w :=
        ⟨x, y, w, hab_tri_preserve_trim_center a ha v hs hxy hyw hxw⟩
      obtain ⟨L, hsub, rest⟩ := ih (trim K v).card (hm ▸ card_lt_card hk) (trim K v) z rfl
        (fun x hx => hl x (trim_sub K v hx)) (fun e he => hz e (trim_sub K v he)) htri' hn
      exact ⟨L, hsub.trans hk.1, rest⟩
    -- 3. Eliminate any unmarked degree-1 vertex (preserves every triangle in Hab!)
    by_cases hd2 : ∀ v, Unmarked a v → ∀ u, s(v, u) ∈ K → ∃ w, w ≠ u ∧ s(v, w) ∈ K
    swap
    · push Not at hd2
      obtain ⟨v, hv, u, hu, hone⟩ := hd2
      have hvu : v ≠ u := not_diag_of_loopless K hl hu
      have hone' : ∀ w, s(v, w) ∈ K → w = u := fun w hw => by_contra fun hwu => hone w hwu hw
      have hKeq : K = insert s(v, u) (trim K v) := insert_trim_one K v u hu hone'
      have hlt : (trim K v).card < m := hm ▸ card_lt_card
        ((Finset.ssubset_iff_of_subset (trim_sub K v)).mpr ⟨_, hu, trimmed K v u⟩)
      have hn : ¬ 0 ≤ (baseLaw (trim K v) z q a).cov := fun hc => hb (hKeq ▸
        deg1_cov (trim K v) z q v u a (trimmed K v) hvu hv hq hc)
      obtain ⟨x, y, w, hxy, hyw, hxw⟩ := htri
      have htri' : ∃ x y w, HabAdj a (trim K v) x y ∧ HabAdj a (trim K v) y w ∧ HabAdj a (trim K v) x w :=
        ⟨x, y, w, hab_tri_preserve_trim_deg1 a v hv u hone' hxy hyw hxw⟩
      obtain ⟨L, hsub, rest⟩ := ih (trim K v).card hlt (trim K v) z rfl
        (fun x hx => hl x (trim_sub K v hx)) (fun e he => hz e (trim_sub K v he)) htri' hn
      exact ⟨L, hsub.trans (trim_sub K v), rest⟩
    -- 4. Reachability between marks (necessary for cov < 0)
    have habK : CE (a 0) (a 1) K := by
      by_contra hn; exact hb (le_of_eq (cov_zero_of_unreach_ab K z q a hn).symm)
    have hcdK : CE (a 2) (a 3) K := by
      by_contra hn; exact hb (le_of_eq (cov_zero_of_unreach_cd K z q a hn).symm)
    have hacK : CE (a 0) (a 2) K := by
      by_contra hn; exact hb (le_of_eq (cov_zero_of_split_comp K z q hq a habK hcdK hn).symm)
    exact ⟨K, Subset.rfl, hl, hz, htri, hme, hnc, hd2, habK, hcdK, hacK, hb⟩

end R1H2R1Closing

theorem main : H1 → H2 → OMA.R_random_cluster_connectivity_positive_correlation_R1.H2 := by
  intro h1 h2 n G q z hq0 hq1 hz a b c d hab hac had hbc hbd hcd Hab Hcd _ _ htri_ab
  classical
  by_contra hfail
  let qd : RC.Hub.Quad (Fin n) := ![a, b, c, d]
  have hqd : Function.Injective qd := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [qd, hab, hac, had, hbc, hbd, hcd,
      hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  have hfail' : ¬ 0 ≤ (RC.Hub.baseLaw G.edgeFinset z q qd).cov := by
    have h1' : ¬ OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality
        G q z (qd 0) (qd 1) (qd 2) (qd 3) := by simpa [qd] using hfail
    exact (RC.Hub.graph_iff G q z qd).not.mp h1'
  have hlG : ∀ x, s(x, x) ∉ G.edgeFinset := fun x hx =>
    G.loopless.irrefl x (SimpleGraph.mem_edgeFinset.mp hx)
  have htriG : ∃ x y w, HabAdj qd G.edgeFinset x y ∧ HabAdj qd G.edgeFinset y w ∧ HabAdj qd G.edgeFinset x w := by
    obtain ⟨x, y, w, hxy, hyw, hxw⟩ := htri_ab
    have toAdj {p r : {w : {v : Fin n // v ≠ b} // w.1 ≠ c ∧ w.1 ≠ d}} (h : Hab.Adj p r) :
        HabAdj qd G.edgeFinset p.1.1 r.1.1 := by
      obtain ⟨hne, u, v, huv, hu, hv⟩ := h
      refine ⟨fun heq => hne (Subtype.ext (Subtype.ext heq)),
        p.1.2, p.2.1, p.2.2, r.1.2, r.2.1, r.2.2,
        u, v, SimpleGraph.mem_edgeFinset.mpr huv,
        by by_cases h' : u = b <;> simp [qd, h'] at hu ⊢ <;> exact hu,
        by by_cases h' : v = b <;> simp [qd, h'] at hv ⊢ <;> exact hv⟩
    exact ⟨x.1.1, y.1.1, w.1.1, toAdj hxy, toAdj hyw, toAdj hxw⟩
  obtain ⟨L, hLsub, hlL, hz', htriL, hme, hnc, hd2, habL, hcdL, hacL, hnbL⟩ :=
    sub_tri_core_descend qd hqd q hq0 hq1 G.edgeFinset.card G.edgeFinset z rfl hlG
      (fun e he => hz e (SimpleGraph.mem_edgeFinset.mp he)) htriG hfail'
  let H : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (L : Set (Sym2 (Fin n)))
  have hH_adj (u v : Fin n) : H.Adj u v ↔ s(u, v) ∈ L := by
    simp only [H, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    exact ⟨fun h => h.1, fun h => ⟨h, fun heq => hlL u (heq ▸ h)⟩⟩
  have hH_ef : ∀ (inst : Fintype H.edgeSet), @SimpleGraph.edgeFinset _ H inst = L := fun inst => by
    ext e; rw [SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ u v => exact hH_adj u v
  have hzH : ∀ e ∈ H.edgeSet, 0 < z e := fun e he =>
    hz' e (hH_ef _ ▸ SimpleGraph.mem_edgeFinset.mpr he)
  have hH_fail : ¬ OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality
      H q z a b c d := by
    have h1' : ¬ OMA.S_random_cluster_connectivity_positive_correlation.CorrelationInequality
        H q z (qd 0) (qd 1) (qd 2) (qd 3) := by
      rw [RC.Hub.graph_iff H q z qd, hH_ef _]
      exact hnbL
    simpa [qd] using h1'
  let HabH : SimpleGraph {w : {v : Fin n // v ≠ b} // w.1 ≠ c ∧ w.1 ≠ d} := {
    Adj := fun x y => x ≠ y ∧ ∃ u v : Fin n, H.Adj u v ∧
      (if u = b then a else u) = x.1.1 ∧ (if v = b then a else v) = y.1.1
    symm := ⟨fun _ _ ⟨h, u, v, huv, hu, hv⟩ => ⟨h.symm, v, u, huv.symm, hv, hu⟩⟩
    loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  let HcdH : SimpleGraph {w : {v : Fin n // v ≠ d} // w.1 ≠ a ∧ w.1 ≠ b} := {
    Adj := fun x y => x ≠ y ∧ ∃ u v : Fin n, H.Adj u v ∧
      (if u = d then c else u) = x.1.1 ∧ (if v = d then c else v) = y.1.1
    symm := ⟨fun _ _ ⟨h, u, v, huv, hu, hv⟩ => ⟨h.symm, v, u, huv.symm, hv, hu⟩⟩
    loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  have htri_abH : ∃ x y w, HabH.Adj x y ∧ HabH.Adj y w ∧ HabH.Adj x w := by
    obtain ⟨x, y, w, hxy, hyw, hxw⟩ := htriL
    let x' : {w : {v : Fin n // v ≠ b} // w.1 ≠ c ∧ w.1 ≠ d} := ⟨⟨x, hxy.2.1⟩, hxy.2.2.1, hxy.2.2.2.1⟩
    let y' : {w : {v : Fin n // v ≠ b} // w.1 ≠ c ∧ w.1 ≠ d} := ⟨⟨y, hxy.2.2.2.2.1⟩, hxy.2.2.2.2.2.1, hxy.2.2.2.2.2.2.1⟩
    let w' : {w : {v : Fin n // v ≠ b} // w.1 ≠ c ∧ w.1 ≠ d} := ⟨⟨w, hyw.2.2.2.2.1⟩, hyw.2.2.2.2.2.1, hyw.2.2.2.2.2.2.1⟩
    have mkAdj {p r : {w : {v : Fin n // v ≠ b} // w.1 ≠ c ∧ w.1 ≠ d}} (h : HabAdj qd L p.1.1 r.1.1) :
        HabH.Adj p r := by
      obtain ⟨hne, _, _, _, _, _, _, u, v, huv, hu, hv⟩ := h
      exact ⟨fun heq => hne (congrArg (fun t => t.1.1) heq), u, v, (hH_adj u v).mpr huv,
        by by_cases h' : u = b <;> simp [qd, h'] at hu ⊢ <;> exact hu,
        by by_cases h' : v = b <;> simp [qd, h'] at hv ⊢ <;> exact hv⟩
    exact ⟨x', y', w', mkAdj hxy, mkAdj hyw, mkAdj hxw⟩
  have hcyc_abH : ∃ u, ∃ p : HabH.Walk u u, p.IsCycle ∧ p.length ≠ 3 := by
    by_contra hno
    push Not at hno
    exact hH_fail (corr_of_no_nontri_ab H q z hq0 hq1 hzH a b c d hab hac had hbc hbd hcd hno)
  have hcyc_cdH : ∃ u, ∃ p : HcdH.Walk u u, p.IsCycle ∧ p.length ≠ 3 := by
    by_contra hno
    push Not at hno
    exact hH_fail (corr_swap_pairs H q z a b c d
      (corr_of_no_nontri_ab H q z hq0 hq1 hzH c d a b hcd hac.symm hbc.symm had.symm hbd.symm hab hno))
  have hno_ab : ¬ H.Adj a b := fun h => hme 0 1 ((hH_adj a b).mp h)
  have hno_ac : ¬ H.Adj a c := fun h => hme 0 2 ((hH_adj a c).mp h)
  have hno_ad : ¬ H.Adj a d := fun h => hme 0 3 ((hH_adj a d).mp h)
  have hno_bc : ¬ H.Adj b c := fun h => hme 1 2 ((hH_adj b c).mp h)
  have hno_bd : ¬ H.Adj b d := fun h => hme 1 3 ((hH_adj b d).mp h)
  have hno_cd : ¬ H.Adj c d := fun h => hme 2 3 ((hH_adj c d).mp h)
  have hUnm (v : Fin n) (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hvd : v ≠ d) :
      RC.Hub.Unmarked qd v := fun i => by fin_cases i <;> simp [qd, hva.symm, hvb.symm, hvc.symm, hvd.symm]
  have hUnm_back (v : Fin n) (hv : RC.Hub.Unmarked qd v) :
      v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d :=
    ⟨(hv 0).symm, (hv 1).symm, (hv 2).symm, (hv 3).symm⟩
  have hncH : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d → (∃ u, H.Adj v u) →
      (H.Adj v a ∧ H.Adj v b ∧ H.Adj v c ∧ H.Adj v d) ∨
      ∃ w, w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ H.Adj v w := by
    intro v hva hvb hvc hvd ⟨u, hu⟩
    rcases hnc v (hUnm v hva hvb hvc hvd) ⟨u, (hH_adj v u).mp hu⟩ with hall | ⟨w, hvw, hw⟩
    · left
      exact ⟨(hH_adj v a).mpr (hall 0), (hH_adj v b).mpr (hall 1),
             (hH_adj v c).mpr (hall 2), (hH_adj v d).mpr (hall 3)⟩
    · right
      obtain ⟨h1', h2', h3', h4'⟩ := hUnm_back w hw
      exact ⟨w, h1', h2', h3', h4', (hH_adj v w).mpr hvw⟩
  have hd2H : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d → ∀ u, H.Adj v u →
      ∃ w, w ≠ u ∧ H.Adj v w := by
    intro v hva hvb hvc hvd u hu
    obtain ⟨w, hwu, hvw⟩ := hd2 v (hUnm v hva hvb hvc hvd) u ((hH_adj v u).mp hu)
    exact ⟨w, hwu, (hH_adj v w).mpr hvw⟩
  by_cases hunm_tri : ∃ u v w,
      u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d ∧
      v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d ∧
      w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧
      H.Adj u v ∧ H.Adj v w ∧ H.Adj u w
  · exact hH_fail (h2 n H q z hq0 hq1 hzH a b c d hab hac had hbc hbd hcd
      hcyc_abH hcyc_cdH htri_abH hno_ab hno_ac hno_ad hno_bc hno_bd hno_cd
      hncH hd2H habL hcdL hacL hunm_tri)
  · push Not at hunm_tri
    exact hH_fail (h1 n H q z hq0 hq1 hzH a b c d hab hac had hbc hbd hcd
      hcyc_abH hcyc_cdH htri_abH hno_ab hno_ac hno_ad hno_bc hno_bd hno_cd
      hncH hd2H habL hcdL hacL (fun u v w hua hub huc hud hva hvb hvc hvd hwa hwb hwc hwd h =>
        hunm_tri u v w hua hub huc hud hva hvb hvc hvd hwa hwb hwc hwd h.1 h.2.1 h.2.2))

end OMA.R_random_cluster_connectivity_positive_correlation_R1_H2_R1
