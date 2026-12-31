import OMAReductions.R_Schinzel_schinzel_conjecture_R1_H2_R2
import Mathlib

-- Credit: @kumagi
/-!
# A parity criterion on the simultaneous cube-root sieve

Linear step of Schinzel's hypothesis H, with the small-prime normalization
of @djinyus. We prove it equivalent to the infinite linear case for
admissible families of at least two forms. For each y retain inputs in [y,y³] for which every absolute
value lies in (1,y³] and is coprime to y!. Each surviving value has
one or two prime factors with multiplicity. In particular, squares
receive the same sign as products of distinct primes.

On this finite set expand the projector onto the all-prime pattern.
A one-sided bound for each nonempty correlation suffices, even with a
deficit of one part in 2^r for a family of r forms. The resulting
lower bound for the fraction of prime tuples is 1/4^r.

A common residue for small primes plus a large multiple of the
factorial of the family size gives a translation preserving the
required local conditions. This proves necessity of H1. The
unconditional local_window lemma only ensures coprimality on the
primorial scale. Both H1 and the one-sided bounds H2 remain open.
-/
namespace OMA.R_Schinzel_schinzel_conjecture_R1_H2_R2_H1_R2
open Finset Polynomial ArithmeticFunction Filter

/-- Simultaneous rough values on arbitrarily late scales. -/
def H1 : Prop :=
  ∀ fs : Finset ℤ[X], (∀ f ∈ fs, BunyakovskyCondition f) → 2 ≤ fs.card →
    (∀ f ∈ fs, f.natDegree = 1) →
    SchinzelCondition fs →
    let V := fun (n : ℕ) (f : ℤ[X]) => (f.eval (n : ℤ)).natAbs
    let S := fun y : ℕ => (Icc y (y^3)).filter fun n => ∀ f ∈ fs,
      1 < V n f ∧ V n f ≤ y^3 ∧ (V n f).Coprime y.factorial
    ∀ M : ℕ, ∃ y : ℕ, M < y ∧ (S y).Nonempty

/-- Each nontrivial signed Liouville correlation on the sifted set
has a lower bound. No upper bound on positive bias is needed. -/
def H2 : Prop :=
  ∀ fs : Finset ℤ[X], (∀ f ∈ fs, BunyakovskyCondition f) → 2 ≤ fs.card →
    (∀ f ∈ fs, f.natDegree = 1) →
    SchinzelCondition fs →
    let V := fun (n : ℕ) (f : ℤ[X]) => (f.eval (n : ℤ)).natAbs
    let S := fun y : ℕ => (Icc y (y^3)).filter fun n => ∀ f ∈ fs,
      1 < V n f ∧ V n f ≤ y^3 ∧ (V n f).Coprime y.factorial
    ∀ T ⊆ fs, T.Nonempty → ∀ᶠ y : ℕ in atTop,
      0 ≤ ((S y).card : ℤ) +
        2^fs.card * (∑ n ∈ S y, ∏ f ∈ T, -liouville (V n f))

lemma prod_lower (y : ℕ) (l : List ℕ) (h : ∀ p ∈ l, y < p) :
    (y+1)^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.length_cons,List.prod_cons,pow_succ,mul_comm]
    exact Nat.mul_le_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

/-- The cubic cutoff makes parity exact on the sifted set. -/
lemma sign_eq (y v : ℕ) (hv : 1 < v) (hu : v ≤ y^3) (hr : v.Coprime y.factorial) :
    (1 : ℤ) + -liouville v = if v.Prime then 2 else 0 := by
  have nz : v ≠ 0 := by omega
  have a : (y+1)^cardFactors v ≤ v := by
    rw [cardFactors_apply]
    apply le_trans _ (le_of_eq (Nat.prod_primeFactorsList nz))
    apply prod_lower
    intro p hp
    have pr := Nat.prime_of_mem_primeFactorsList hp
    have div := Nat.dvd_of_mem_primeFactorsList hp
    exact lt_of_not_ge fun le => Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,pr,div,pr.dvd_factorial.mpr le⟩ hr
  have b : cardFactors v < 3 := by
    by_contra! h
    have e := (Nat.pow_le_pow_right (show 0 < y+1 by omega) h).trans (a.trans hu)
    exact (Nat.pow_lt_pow_left (Nat.lt_succ_self y) (by decide : 3 ≠ 0)).not_ge e
  have c := cardFactors_pos_iff_one_lt.mpr hv
  rw [liouville_apply nz]
  split
  next hp => norm_num [cardFactors_eq_one_iff_prime.mpr hp]
  next hp =>
    have : cardFactors v ≠ 1 := mt cardFactors_eq_one_iff_prime.mp hp
    norm_num [show cardFactors v = 2 by omega]

/-- Quantitative form for any finite table of sifted values.
The characters on subsets include the empty product, contributing
exactly the number of rows. -/
theorem parity_count {ι : Type*} [DecidableEq ι] (s : Finset ι) (S : Finset ℕ)
    (v : ℕ → ι → ℕ) (y : ℕ)
    (sift : ∀ n ∈ S, ∀ i ∈ s,
      1 < v n i ∧ v n i ≤ y^3 ∧ (v n i).Coprime y.factorial)
    (corr : ∀ T ⊆ s, T.Nonempty → 0 ≤ (S.card : ℤ) +
      2^s.card * (∑ n ∈ S, ∏ i ∈ T, -liouville (v n i))) :
    S.card ≤ 4^s.card * (S.filter fun n => ∀ i ∈ s, (v n i).Prime).card := by
  classical
  let A := fun T : Finset ι => ∑ n ∈ S, ∏ i ∈ T, -liouville (v n i)
  let G := S.filter fun n => ∀ i ∈ s, (v n i).Prime
  have proj (n) (hn : n ∈ S) :
      (∑ T ∈ s.powerset, ∏ i ∈ T, -liouville (v n i)) =
        if (∀ i ∈ s, (v n i).Prime) then (2 : ℤ)^s.card else 0 := by
    rw [← prod_one_add]
    split
    next all =>
      rw [← prod_const]
      apply prod_congr rfl
      intro i hi
      obtain ⟨a,b,c⟩ := sift n hn i hi
      rw [sign_eq y _ a b c,if_pos (all i hi)]
    next bad =>
      push Not at bad
      obtain ⟨i,hi,bad⟩ := bad
      obtain ⟨a,b,c⟩ := sift n hn i hi
      exact prod_eq_zero hi (by rw [sign_eq y _ a b c,if_neg bad])
  have total : ∑ T ∈ s.powerset, A T = (G.card : ℤ) * 2^s.card := by
    unfold A
    rw [sum_comm]
    refine (sum_congr rfl proj).trans ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  have empty : A ∅ = S.card := by simp [A]
  have mem : (∅ : Finset ι) ∈ s.powerset := mem_powerset.mpr (empty_subset _)
  have e := sum_erase_add s.powerset A mem
  rw [empty,total] at e
  have bound : 0 ≤ ∑ T ∈ s.powerset.erase ∅, ((S.card : ℤ) + 2^s.card * A T) := by
    apply sum_nonneg
    intro T ht
    obtain ⟨hne,ht⟩ := mem_erase.mp ht
    exact corr T (mem_powerset.mp ht) (nonempty_iff_ne_empty.mpr hne)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,card_erase_of_mem mem,
    Nat.cast_sub (card_pos.mpr ⟨_,mem⟩),card_powerset,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at bound
  have res : (S.card : ℤ) ≤ 4^s.card * G.card := by
    rw [show (4:ℤ) = 2*2 by norm_num,mul_pow]
    linarith only [bound,congrArg (fun z : ℤ => (2 : ℤ)^s.card*z) e]
  exact_mod_cast res

/-- Check all local conditions. At a large prime, each primitive linear
form forbids at most one element of the residue field. -/
theorem admissible (fs : Finset ℤ[X]) (bun : ∀ f ∈ fs, BunyakovskyCondition f)
    (lin : ∀ f ∈ fs, f.natDegree = 1)
    (loc : ∀ p ≤ fs.card, p.Prime → ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.coeff 0) :
    SchinzelCondition fs := by
  classical
  intro p hp
  by_cases small : p ≤ fs.card
  · exact ⟨0,fun f hf => by simpa [coeff_zero_eq_eval_zero] using loc p small hp f hf⟩
  let : Fact p.Prime := ⟨hp⟩
  let g := fun f : ℤ[X] => f.map (Int.castRingHom (ZMod p))
  have nz (f) (hf : f ∈ fs) : g f ≠ 0 := by
    intro bad
    have prim := (bun f hf).2.1.isPrimitive (by rw [lin f hf];decide)
    have pr : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
    apply pr.not_isUnit
    apply isPrimitive_iff_isUnit_of_C_dvd.mp prim
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa [g,coeff_map] using congrArg (fun F : (ZMod p)[X] => F.coeff i) bad
  let U := fs.biUnion fun f => (g f).roots.toFinset
  have le : U.card ≤ fs.card := by
    calc
      _ ≤ ∑ f ∈ fs, (g f).roots.toFinset.card := card_biUnion_le
      _ ≤ ∑ _f ∈ fs, 1 := by
        apply sum_le_sum
        intro f hf
        exact (Multiset.toFinset_card_le _).trans
          ((card_roots' (g f)).trans (natDegree_map_le.trans_eq (lin f hf)))
      _ = _ := by simp
  have miss : ∃ a : ZMod p, a ∉ U := by
    by_contra! h
    have all : (univ : Finset (ZMod p)) ⊆ U := fun a _ => h a
    have sz := (card_le_card all).trans le
    rw [card_univ,ZMod.card] at sz
    exact small sz
  obtain ⟨a,ha⟩ := miss
  refine ⟨a.val,fun f hf hd => ha (mem_biUnion.mpr ⟨f,hf,?_⟩)⟩
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots (nz f hf)).mpr
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have e (k : ℕ) : ((f.eval (k : ℤ) : ℤ) : ZMod p) = (g f).eval (k : ZMod p) := by simp [g]
  rw [e,ZMod.natCast_zmod_val] at zero
  exact zero

/-- Unconditionally, even nonlinear admissible systems survive the
finite sieve in every interval of primorial length. -/
theorem local_window (fs : Finset ℤ[X]) (loc : SchinzelCondition fs) (y a : ℕ) :
    ∃ n ∈ Ico a (a + primorial y), ∀ f ∈ fs,
      (f.eval (n : ℤ)).natAbs.Coprime y.factorial := by
  obtain ⟨r,hr⟩ := OMA.R_Schinzel_schinzel_conjecture_R1_H2_R2.common_residue loc y
  let P := primorial y
  let t : ℕ := (r + P - a%P) % P
  have pos : 0 < P := primorial_pos _
  have lt := Nat.mod_lt a pos
  have tt : t < P := Nat.mod_lt _ pos
  have e : a+t ≡ r [MOD P] := by
    calc
      a+t ≡ a%P+(r+P-a%P) [MOD P] := (Nat.mod_modEq _ _).symm.add (Nat.mod_modEq _ _)
      _ = r+P := by omega
      _ ≡ r [MOD P] := by simp [Nat.ModEq]
  refine ⟨a+t,mem_Ico.mpr ⟨by omega,show a+t < a+P by omega⟩,?_⟩
  intro f hf
  by_contra hn
  obtain ⟨p,hp,hdiv,hfac⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have le := hp.dvd_factorial.mp hfac
  have eq : ((a+t : ℕ) : ZMod p) = (r : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (e.of_dvd (hp.dvd_primorial_iff.mpr le))
  have eval (k : ℕ) : ((f.eval (k : ℤ) : ℤ) : ZMod p) =
      (f.map (Int.castRingHom (ZMod p))).eval (k : ZMod p) := by simp
  have hd : (p : ℤ) ∣ f.eval ((a+t : ℕ) : ℤ) := by
    rw [← Int.dvd_natAbs]
    exact_mod_cast hdiv
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  rw [eval,eq,← eval] at h0
  exact hr p le hp f hf ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)

lemma linear_sum (fs : Finset ℤ[X]) (lin : ∀ f ∈ fs, f.natDegree = 1) :
    (∑ f ∈ fs, f.natDegree) = fs.card := by
  exact (sum_congr rfl lin).trans (by simp)

theorem main : H1 → H2 → OMA.R_Schinzel_schinzel_conjecture_R1_H2_R2.H1 := by
  classical
  intro rough bias fs bun size lin loc
  rw [linear_sum fs lin] at loc
  have adm := admissible fs bun lin loc
  let V := fun (n : ℕ) (f : ℤ[X]) => (f.eval (n : ℤ)).natAbs
  let S := fun y : ℕ => (Icc y (y^3)).filter fun n => ∀ f ∈ fs,
      1 < V n f ∧ V n f ≤ y^3 ∧ (V n f).Coprime y.factorial
  have ev : ∀ᶠ y : ℕ in atTop, ∀ T ∈ fs.powerset.erase ∅,
      0 ≤ ((S y).card : ℤ) +
        2^fs.card * (∑ n ∈ S y, ∏ f ∈ T, -liouville (V n f)) := by
    apply (eventually_all_finset _).mpr
    intro T h
    obtain ⟨ne,sub⟩ := mem_erase.mp h
    exact bias fs bun size lin adm T (mem_powerset.mp sub) (nonempty_iff_ne_empty.mpr ne)
  obtain ⟨M,hm⟩ := eventually_atTop.1 ev
  obtain ⟨y,hy,hS⟩ := rough fs bun size lin adm M
  have b := parity_count fs (S y) V y (fun _ hn => (mem_filter.mp hn).2)
    (fun T sub ne => hm y hy.le T (mem_erase.mpr
      ⟨nonempty_iff_ne_empty.mp ne,mem_powerset.mpr sub⟩))
  have positive := (card_pos.mpr hS).trans_le b
  obtain ⟨n,hn⟩ := card_pos.mp (Nat.pos_of_mul_pos_left positive)
  exact ⟨n,(mem_filter.mp hn).2⟩

lemma eval_linear {f : ℤ[X]} (hf : f.natDegree = 1) (z : ℤ) :
    f.eval z = f.coeff 1 * z + f.coeff 0 := by
  calc
    f.eval z = (C (f.coeff 1) * X + C (f.coeff 0)).eval z :=
      congrArg (eval z) (eq_X_add_C_of_natDegree_le_one hf.le)
    _ = _ := by simp

/-- Start at an admissible residue and translate further by a multiple
of the small primes. The Taylor equivalence argument
follows the parent reduction by @djinyus. -/
lemma late (h : OMA.R_Schinzel_schinzel_conjecture_R1_H2_R2.H1) (fs : Finset ℤ[X])
    (bun : ∀ f ∈ fs, BunyakovskyCondition f) (size : 2 ≤ fs.card)
    (lin : ∀ f ∈ fs, f.natDegree = 1)
    (loc : SchinzelCondition fs)
    (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime := by
  classical
  obtain ⟨r,hr⟩ := OMA.R_Schinzel_schinzel_conjecture_R1_H2_R2.common_residue loc fs.card
  let m := (N+1) * fs.card.factorial
  let s := r + m
  let t := taylor (s : ℤ)
  let gs := fs.image t
  have sz : gs.card = fs.card := card_image_of_injective _ (taylor_injective _)
  have lg : ∀ g ∈ gs, g.natDegree = 1 := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    simpa [t] using lin f hf
  have bg : ∀ g ∈ gs, BunyakovskyCondition g := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    have b := bun f hf
    have irr : Irreducible (taylorEquiv (s : ℤ) f) := (MulEquiv.irreducible_iff _).mpr b.2.1
    exact ⟨by simpa only [t,degree_taylor] using b.1,irr,
      by simpa only [t,leadingCoeff_taylor] using b.2.2⟩
  have cg : ∀ p ≤ ∑ g ∈ gs, g.natDegree, p.Prime → ∀ g ∈ gs, ¬ (p : ℤ) ∣ g.coeff 0 := by
    rw [linear_sum gs lg,sz]
    intro p hp pr g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    unfold t
    rw [taylor_coeff_zero,eval_linear (lin f hf)]
    have div : (p : ℤ) ∣ (m : ℤ) := by
      exact_mod_cast dvd_mul_of_dvd_right (pr.dvd_factorial.mpr hp) (N+1)
    rw [show (s : ℤ) = r + (m : ℤ) by simp [s],mul_add,add_right_comm]
    intro e
    apply hr p hp pr f hf
    rw [eval_linear (lin f hf)]
    exact (dvd_add_left (dvd_mul_of_dvd_right div _)).mp e
  obtain ⟨n,hn⟩ := h gs bg (by omega) lg cg
  have b : N+1 ≤ m := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  refine ⟨n+s,by unfold s;omega,fun f hf => ?_⟩
  simpa [t,taylor_eval] using hn _ (mem_image_of_mem t hf)

/-- The normalized target is equivalent to the infinite form of
Dickson's conjecture for families with at least two members. -/
theorem dickson_iff : OMA.R_Schinzel_schinzel_conjecture_R1_H2_R2.H1 ↔
  ∀ fs : Finset ℤ[X], (∀ f ∈ fs, BunyakovskyCondition f) → 2 ≤ fs.card →
    (∀ f ∈ fs, f.natDegree = 1) → SchinzelCondition fs →
    {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}.Infinite := by
  constructor
  · intro h fs bun size lin loc
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨n,hn,hp⟩ := late h fs bun size lin loc N
    exact ⟨n,hp,hn⟩
  · intro h fs bun size lin loc
    rw [linear_sum fs lin] at loc
    exact (h fs bun size lin (admissible fs bun lin loc)).nonempty

/-- For all large n the scale y = floor(n/2) places every form in
the required range. The bound uses absolute values on both coefficients. -/
lemma growth {f : ℤ[X]} (lin : f.natDegree = 1) (n y : ℕ)
    (lo : 2*y ≤ n) (hi : n ≤ 3*y)
    (bound : 3*(f.coeff 1).natAbs + (f.coeff 0).natAbs < y) :
    y < (f.eval (n : ℤ)).natAbs ∧ (f.eval (n : ℤ)).natAbs ≤ y^3 := by
  have nz : f.coeff 1 ≠ 0 := by
    rw [← lin]
    exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at lin)
  have nn : 0 < (f.coeff 1).natAbs := Int.natAbs_pos.mpr nz
  rw [eval_linear lin]
  have a := Int.natAbs_add_le (f.coeff 1 * (n : ℤ) + f.coeff 0) (-(f.coeff 0))
  rw [add_neg_cancel_right,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at a
  have b := Int.natAbs_add_le (f.coeff 1 * (n : ℤ)) (f.coeff 0)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at b
  constructor
  · have := Nat.le_mul_of_pos_left n nn
    omega
  · apply b.trans
    have hy : 1 ≤ y := by omega
    calc
      _ ≤ (3*(f.coeff 1).natAbs + (f.coeff 0).natAbs)*y := by
        nlinarith [Nat.mul_le_mul_left (f.coeff 1).natAbs hi,
          Nat.le_mul_of_pos_right (f.coeff 0).natAbs hy]
      _ ≤ y*y := Nat.mul_le_mul_right _ bound.le
      _ ≤ y^3 := by rw [← sq];exact Nat.pow_le_pow_right hy (by decide)

theorem necessary (h : OMA.R_Schinzel_schinzel_conjecture_R1_H2_R2.H1) : H1 := by
  intro fs bun size lin loc V S M
  let c := fun f : ℤ[X] => 3*(f.coeff 1).natAbs + (f.coeff 0).natAbs
  let R := M + 3 + ∑ f ∈ fs, c f
  obtain ⟨n,hn,pr⟩ := late h fs bun size lin loc (2*R)
  let y := n/2
  have big : R ≤ y := by unfold y;omega
  have hR : M+3 ≤ R := Nat.le_add_right _ _
  have hi : n ≤ 3*y := by unfold y at *;omega
  have lo : 2*y ≤ n := by unfold y;omega
  have top : n ≤ y^3 := by
    apply hi.trans
    exact (show 3*y ≤ y*y by nlinarith).trans
      (by rw [← sq];exact Nat.pow_le_pow_right (by omega) (by decide))
  refine ⟨y,by omega,n,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,top⟩,?_⟩⟩
  intro f hf
  have little : c f ≤ ∑ g ∈ fs, c g :=
    single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hf
  have bd : c f < y := by unfold R at big;omega
  obtain ⟨lower,upper⟩ := growth (lin f hf) n y lo hi bd
  exact ⟨(pr f hf).one_lt,upper,(pr f hf).coprime_iff_not_dvd.mpr
    (fun d => lower.not_ge ((pr f hf).dvd_factorial.mp d))⟩


end OMA.R_Schinzel_schinzel_conjecture_R1_H2_R2_H1_R2
