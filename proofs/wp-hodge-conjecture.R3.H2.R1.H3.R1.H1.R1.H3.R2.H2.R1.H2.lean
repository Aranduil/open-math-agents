import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1

-- Step wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R2.H2.R1.H2
-- The support fixes finitely many starting forms independent of K
-- and b. In each degree the last k exponents determine the first.

-- Use the irrelevant-ideal argument of @vavo, adapted to all degrees.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H1.lean
open OMA.S_wp_hodge_conjecture MvPolynomial Module
noncomputable section
namespace RowGrowth

abbrev Pol (n : Nat) := MvPolynomial (Fin (n+1)) Complex
abbrev Vec (n : Nat) := Fin (n+1) -> Complex
def form {n : Nat} (c : Vec n) : Pol n :=
  Finset.univ.sum fun i => C (c i) * X i

lemma degreeRange {n : Nat} (J : Ideal (Pol n))
    (h : forall v, Membership.mem (zeroLocus Complex J) v -> v = 0) :
    Exists fun d => forall b : Nat, d <= b -> forall p : Pol n,
      p.IsHomogeneous b -> Membership.mem J p := by
  classical
  let A : Ideal (Pol n) := Ideal.span (Set.range X)
  have inc : A <= J.radical := by
    rw [<- vanishingIdeal_zeroLocus_eq_radical (K := Complex)]
    apply Ideal.span_le.mpr
    intro f hf
    refine Exists.elim hf fun j eq => ?_
    rw [<- eq]
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    simp [h z hz]
  refine (Ideal.exists_pow_le_of_le_radical_of_fg inc
    (isNoetherian_def.mp inferInstance A)).elim fun d hd => Exists.intro d ?_
  intro b db p hp
  apply hd
  apply Ideal.pow_le_pow_right db
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine Exists.intro (MvPolynomial.map C p) (And.intro (hp.map C) ?_)
  rw [eval_map]
  simp

lemma projectProduct {n : Nat} (p f : Pol n) (h : f.IsHomogeneous 1) (b : Nat) :
    homogeneousComponent (b+1) (p * f) = homogeneousComponent b p * f := by
  conv_lhs => rw [<- sum_homogeneousComponent p, Finset.sum_mul, map_sum]
  rw [Finset.sum_eq_single b]
  . exact homogeneousComponent_eq_self
      ((show (homogeneousComponent b p).IsHomogeneous b from homogeneousComponent_mem _ _).mul h)
  . intro j _ ne
    have hj : (homogeneousComponent j p).IsHomogeneous j := homogeneousComponent_mem _ _
    rw [homogeneousComponent_of_mem (hj.mul h), if_neg (by omega)]
  . intro miss
    rw [homogeneousComponent_eq_zero b p (by
      have no : Not (b < p.totalDegree + 1) := fun lt => miss (Finset.mem_range.mpr lt)
      omega), zero_mul, map_zero]

-- The equation ideal is homogeneous. Split off the row ideal, then
-- project each coefficient down to the single component of degree b.
set_option maxHeartbeats 800000 in
lemma decrease {n k : Nat} {Z : Set (HSpace n)} (small : SmallSupport n k Z) :
    Exists fun l : Fin (k+1) -> Pol n => Exists fun d : Nat =>
      forall b : Nat, d <= b+1 -> forall p : Pol n, p.IsHomogeneous (b+1) ->
        Exists fun q : Fin (k+1) -> Pol n =>
          And (forall i, (q i).IsHomogeneous b)
            (forall z : Vec n, Not (z = 0) -> Membership.mem Z (projPt z) ->
              eval z p = Finset.univ.sum (fun i => eval z (q i) * eval z (l i))) := by
  classical
  refine small.1.elim fun E eq => ?_
  refine small.2.elim fun L ok => ?_
  let l (i) := form (L i)
  let J := Ideal.span E
  let I := J + Ideal.span (Set.range l)
  have hz : forall v, Membership.mem (zeroLocus Complex I) v -> v = 0 := by
    intro z h
    by_contra nz
    have v := mem_zeroLocus_iff.mp h
    have inside : Membership.mem Z (projPt z) := by
      refine (eq.2 _).mpr (Exists.intro z (And.intro nz (And.intro rfl ?_)))
      intro f hf
      rw [<- aeval_eq_eval]
      exact v f (Ideal.mem_sup_left (Ideal.subset_span hf))
    refine (ok z nz inside).elim fun i ne => ?_
    apply ne
    have w := v (l i) (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self i)))
    simpa [l, form] using w
  refine (degreeRange I hz).elim fun d hd => Exists.intro l (Exists.intro d ?_)
  intro b big p hp
  let : GradedAlgebra (homogeneousSubmodule (Fin (n+1)) Complex) := MvPolynomial.gradedAlgebra
  have hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (n+1)) Complex) := by
    exact Ideal.homogeneous_span _ _ (fun f hf => eq.1 f hf)
  refine (Submodule.mem_sup.mp (hd (b+1) big p hp)).elim fun u hu => ?_
  refine hu.2.elim fun w hw => ?_
  refine (Ideal.mem_span_range_iff_exists_fun.mp hw.1).elim fun q hq => ?_
  refine Exists.intro (fun i => homogeneousComponent b (q i))
    (And.intro (fun i => homogeneousComponent_mem _ _) ?_)
  intro z nz iz
  have kill : J <= RingHom.ker (eval z) := by
    apply Ideal.span_le.mpr
    intro f hf
    apply RingHom.mem_ker.mpr
    refine ((eq.2 _).mp iz).elim fun v hv => ?_
    refine ((Route04.Cap.same_line nz hv.1) hv.2.1.symm).elim fun c hc => ?_
    have ray : z = HSMul.hSMul c v := funext hc.2
    rw [ray, Route04.Cap.eval_smul (eq.1 f hf).choose_spec, hv.2.2 f hf, mul_zero]
  have zero := RingHom.mem_ker.mp (kill (homogeneousComponent_mem_of_mem hJ hu.1 (b+1)))
  have identity := congrArg (homogeneousComponent (b+1)) hw.2
  rw [homogeneousComponent_eq_self hp, map_add, <- hq, map_sum] at identity
  rw [<- identity, map_add, zero, zero_add, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have deg : (l i).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun j _ =>
    (isHomogeneous_C _ (L i j)).mul (isHomogeneous_X Complex j))
  rw [projectProduct _ _ deg, map_mul]

end RowGrowth
end

open Module
noncomputable section
namespace RowGrowth

variable {I T : Type} {k : Nat}

def term (r : Fin (k+1) -> T -> Complex) (v : T -> Complex)
    (u : Fin (k+1) -> Nat) : T -> Complex :=
  v * Finset.univ.prod (fun j => r j ^ u j)

def words (r : Fin (k+1) -> T -> Complex) (v : I -> T -> Complex)
    (d : I -> Nat) (b : Nat) : Submodule Complex (T -> Complex) :=
  Submodule.span Complex {x | Exists fun i => Exists fun u : Fin (k+1) -> Nat =>
    And (d i + Finset.univ.sum u = b) (term r (v i) u = x)}

lemma initial (r : Fin (k+1) -> T -> Complex) (v : I -> T -> Complex)
    (d : I -> Nat) (i : I) :
    Membership.mem (words r v d (d i)) (v i) := by
  apply Submodule.subset_span
  refine Exists.intro i (Exists.intro (fun _ => 0) (And.intro ?_ ?_))
  . simp
  . simp [term]

lemma extend (r : Fin (k+1) -> T -> Complex) (v : I -> T -> Complex)
    (d : I -> Nat) (b : Nat) (j : Fin (k+1)) {x : T -> Complex}
    (hx : Membership.mem (words r v d b) x) :
    Membership.mem (words r v d (b+1)) (x * r j) := by
  classical
  unfold words at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    refine Exists.elim hy fun i a => ?_
    refine Exists.elim a fun u hu => ?_
    apply Submodule.subset_span
    let w (l : Fin (k+1)) := u l + if j = l then 1 else 0
    refine Exists.intro i (Exists.intro w (And.intro ?_ ?_))
    . simp only [w, Finset.sum_add_distrib]
      rw [<- add_assoc, hu.1]
      simp
    . rw [<- hu.2]
      simp only [term, w, pow_add, Finset.prod_mul_distrib]
      rw [<- mul_assoc]
      congr 1
      simp
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hy

-- Encode all exponent vectors of prescribed total by their last k
-- coordinates. The unused codes simply give more possible generators.
lemma count [Fintype I] [Fintype T] (r : Fin (k+1) -> T -> Complex)
    (v : I -> T -> Complex) (d : I -> Nat) (b : Nat) :
    finrank Complex (words r v d b) <= Fintype.card I * (b+1)^k := by
  classical
  let A := Prod I (Fin k -> Fin (b+1))
  let tail (a : A) : Fin k -> Nat := fun j => (a.2 j).val
  let code (a : A) : Fin (k+1) -> Nat :=
    Fin.cons (b - d a.1 - Finset.univ.sum (tail a)) (tail a)
  let col (a : A) := term r (v a.1) (code a)
  let e := Pi.basisFun Complex A
  let M := e.constr Complex col
  have sub : words r v d b <= LinearMap.range M := by
    apply Submodule.span_le.mpr
    intro x hx
    refine Exists.elim hx fun i hi => ?_
    refine Exists.elim hi fun u hu => ?_
    have total := hu.1
    have small (j : Fin k) : u j.succ < b+1 := by
      have le := Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j.succ)
      exact Nat.lt_succ_of_le (le.trans ((Nat.le_add_left _ (d i)).trans (le_of_eq total)))
    let a : A := (i, fun j => Fin.mk (u j.succ) (small j))
    have eq : code a = u := by
      funext j
      refine Fin.cases ?_ (fun _ => ?_) j
      . rw [Fin.sum_univ_succ] at total
        change b - d i - (Finset.univ.sum fun j : Fin k => u j.succ) = u 0
        omega
      . simp [code, tail, a]
    refine Exists.intro (e a) ?_
    change e.constr Complex col (e a) = x
    rw [Module.Basis.constr_basis]
    unfold col
    rw [eq]
    exact hu.2
  apply (Submodule.finrank_mono sub).trans
  have bound := M.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at bound
  have card : Fintype.card A = Fintype.card I * (b+1)^k := by simp [A]
  rw [<- card, <- bound]
  exact Nat.le_add_right _ _

end RowGrowth
end

open OMA.S_wp_hodge_conjecture MvPolynomial Module RowGrowth

-- For each of the finitely many initial degrees fix a basis before
-- choosing the sample. Its evaluation may be dependent or zero.
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1.H2 := by
  classical
  intro n k Z small
  refine (decrease small).elim fun l hl => ?_
  refine hl.elim fun d step => ?_
  let V (a : Nat) := homogeneousSubmodule (Fin (n+1)) Complex a
  have finite (a : Nat) : Module.Finite Complex (V a) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg _ _ a)
  let I := Sigma fun a : Fin (d+1) => Fin (finrank Complex (V a.val))
  let deg (i : I) := i.1.val
  let seed (i : I) : Pol n := (finBasis Complex (V i.1.val) i.2).val
  refine Exists.intro (Fintype.card I) ?_
  intro b K good
  let ev := LinearMap.pi fun z : K => (aeval (R := Complex) z.val).toLinearMap
  let r := fun j => ev (l j)
  let v := fun i => ev (seed i)
  have start (a : Nat) (ha : a <= d) (p : Pol n) (hp : p.IsHomogeneous a) :
      Membership.mem (words r v deg a) (ev p) := by
    let z : V a := Subtype.mk p hp
    let B := finBasis Complex (V a)
    let L := ev.comp (V a).subtype
    change Membership.mem (words r v deg a) (L z)
    rw [<- B.sum_repr z, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    apply Submodule.smul_mem
    exact initial r v deg (Sigma.mk (Fin.mk a (Nat.lt_succ_of_le ha)) j)
  have generated (a : Nat) (p : Pol n) (hp : p.IsHomogeneous a) :
      Membership.mem (words r v deg a) (ev p) := by
    induction a generalizing p with
    | zero => exact start 0 (Nat.zero_le _) p hp
    | succ a ih =>
      by_cases low : a+1 <= d
      . exact start _ low p hp
      refine (step a (by omega) p hp).elim fun q hq => ?_
      have hv : ev p = Finset.univ.sum (fun i => ev (q i) * r i) := by
        funext z
        rw [Finset.sum_apply]
        have h := good z.val z.property
        have nz : Not (z.val = 0) := by
          intro zero
          have u := h.1
          rw [zero, norm_zero] at u
          exact zero_ne_one u
        exact hq.2 z.val nz h.2
      rw [hv]
      apply Submodule.sum_mem
      intro i _
      exact RowGrowth.extend r v deg a i (ih _ (hq.1 i))
  refine le_trans (Submodule.finrank_mono ?_) (RowGrowth.count r v deg b)
  apply Submodule.span_le.mpr
  intro f hf
  refine Exists.elim hf fun p h => ?_
  have eq : ev p = f := funext h.2
  rw [<- eq]
  exact generated b p h.1
