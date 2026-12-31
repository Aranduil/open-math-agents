import OMAReductions.R_CramerConjecture_cramer_conjecture_R3
import Mathlib

-- Credit: @kumagi
/-!
# A necessary interval sieve bound and a relative factorial moment

This concerns @Ethant35's upper moment for Cramér's conjecture.
The reference weight has period at most 4^k. Each translate occurs
at least 2^(3k+5) times in the block. Consequently the upper moment
alone forces the small-prime sieve to leave many survivors on every
translate, even if the product term vanishes identically.

For sufficiency allow the sieve and product counts to vary together.
Normalize the factorial moment of order 32k separately in each window.
The sieve hypothesis amplifies under tiling, so only a cofinal set of
fixed width coefficients is needed for the moment estimate.
The Chinese remainder theorem turns this into a bound against one
arbitrary residue class per prime. For context see the interval sieve
in Banks, Ford and Tao (https://arxiv.org/abs/1908.08613). Here the
cutoff is k at length a k². Both inputs are open.

The sibling reduction .R1 suggested using a factorial moment. Here
large product counts on windows with more sieve survivors are allowed.
Only H1 is proved necessary. No implication from a prime gap bound
back to either input is claimed.
-/

namespace OMA.R_CramerConjecture_cramer_conjecture_R3_H2_R2
open Finset Filter

/-- Delete one residue class per prime up to k, with arbitrary offsets f.
This is necessary at the very same width as the target. -/
def H1 : Prop :=
  ∃ a : ℕ, 0 < a ∧ ∀ᶠ k : ℕ in atTop,
    ∀ f : ℕ → ℕ,
      (3*k+6) * (7*k) ≤
        ((Ioc 0 (a*k^2)).filter fun i => ∀ p ∈ Nat.primesLE k, ¬ p ∣ f p + i).card *
          (2 * Nat.log 2 k)

/-- A single order of the normalized binomial moment. The maximum
keeps the denominator nonzero even at small widths. -/
def H2 : Prop :=
  ∀ A : ℕ, ∃ b : ℕ, A ≤ b ∧ ∀ᶠ k : ℕ in atTop,
    let w := b * k^2
    let P := (Ioc (2^(2*k+2)) (2^(3*k+4))).filter Nat.Prime
    let Q := (P ×ˢ P).image fun t => t.1 * t.2
    let F (z : ℕ) := if z.Coprime k.factorial then 2 * Nat.log 2 k else 0
    let D (x : ℕ) := (∑ z ∈ Ioc x (x+w), F z) / (7*k)
    let C (x : ℕ) := ((Ioc x (x+w)).filter fun z => z ∈ Q).card
    (2 : ℚ)^(8*k) * (∑ x ∈ Icc (2^(5*k)) (2^(5*k+6)),
      ((C x).choose (32*k) : ℚ) / (max 1 ((D x).choose (32*k)) : ℕ)) < 1

/-- A near miss at level d still contributes a fixed fraction of the
order-r subsets. -/
lemma ratio (c d k r : ℕ) (hd : 128*k ≤ d) (hc : d ≤ c+7*k)
    (hr : r ≤ 32*k) :
    7^r * d.choose r ≤ 8^r * c.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h : 7*(d-r) ≤ 8*(c-r) := by omega
    have z := Nat.mul_le_mul (ih (by omega)) h
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
    rw [mul_assoc,mul_assoc (8^r.succ),Nat.choose_succ_right_eq,Nat.choose_succ_right_eq,
      pow_succ,pow_succ]
    convert z using 1 <;> ring

lemma gap (c d k : ℕ) (hd : 128*k ≤ d)
    (h : (2 : ℚ)^(8*k) * ((c.choose (32*k) : ℚ) /
      (max 1 (d.choose (32*k)) : ℕ)) < 1) :
    c + 7*k < d := by
  have pos : 0 < d.choose (32*k) := Nat.choose_pos (by omega)
  rw [max_eq_right pos,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
  have bad : 2^(8*k) * c.choose (32*k) < d.choose (32*k) := by exact_mod_cast h
  by_contra! hc
  have e : 8^(32*k) ≤ 7^(32*k) * 2^(8*k) := by
    rw [show 32*k = 4*(8*k) by omega,pow_mul 8 4,pow_mul 7 4,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  exact (Nat.mul_lt_mul_of_pos_left bad (by positivity : 0 < 7^(32*k))).not_ge
    ((ratio c d k _ hd hc le_rfl).trans ((Nat.mul_le_mul_right _ e).trans_eq (mul_assoc _ _ _)))

lemma periodic (k w x y : ℕ) (h : x ≡ y [MOD primorial k]) :
    let F (z : ℕ) := if z.Coprime k.factorial then 2 * Nat.log 2 k else 0
    ∑ z ∈ Ioc x (x+w), F z = ∑ z ∈ Ioc y (y+w), F z := by
  intro F
  have same (a : ℕ) : F (x+a) = F (y+a) := by
    have eq : (x+a).Coprime k.factorial ↔ (y+a).Coprime k.factorial := by
      apply not_iff_not.mp
      rw [Nat.Prime.not_coprime_iff_dvd,Nat.Prime.not_coprime_iff_dvd]
      exact exists_congr fun p => and_congr_right fun hp =>
        and_congr_left fun hf => (h.add_right a).dvd_iff
          (hp.dvd_primorial_iff.mpr (hp.dvd_factorial.mp hf))
    simp only [F,eq]
  induction w with
  | zero => simp
  | succ w ih =>
    rw [← sum_Ioc_consecutive F (show x ≤ x+w by omega) (by omega : x+w ≤ x+w.succ),
      ← sum_Ioc_consecutive F (show y ≤ y+w by omega) (by omega : y+w ≤ y+w.succ),ih]
    have u (z : ℕ) : Ioc (z+w) (z+w.succ) = {z+w.succ} := by
      ext a
      rw [mem_Ioc,mem_singleton]
      omega
    rw [u,u,sum_singleton,sum_singleton,same]

/-- Each primorial class is represented at least 32·8^k times. -/
lemma copies (k y : ℕ) : ∃ S ⊆ Icc (2^(5*k)) (2^(5*k+6)),
    S.card = 2^(3*k+5) ∧ ∀ x ∈ S, x ≡ y [MOD primorial k] := by
  let p := primorial k
  let X : ℕ := 2^(5*k)
  let n : ℕ := 2^(3*k+5)
  let f := fun i => y%p + (X/p + 1 + i)*p
  have pp : 0 < p := primorial_pos k
  have many : n*p ≤ X*32 := by
    have b : p ≤ 2^(2*k) := by rw [pow_mul]; exact primorial_le_four_pow k
    calc
      _ ≤ n * 2^(2*k) := Nat.mul_le_mul_left _ b
      _ = X*32 := by
        unfold n X
        rw [← pow_add,show 3*k+5+2*k=5*k+5 by omega,pow_add]
        rfl
  have inj : Function.Injective f := by
    intro a b e
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right pp (Nat.add_left_cancel e))
  refine ⟨(range n).image f,?_,by rw [card_image_of_injective _ inj,card_range],?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have up := (Nat.mul_le_mul_right p (mem_range.mp hi : i+1 ≤ n)).trans many
    have e := Nat.mod_add_div X p
    have ml := Nat.mod_lt X pp
    have yl := Nat.mod_lt y pp
    have u : p ≤ X := by
      have a := primorial_le_four_pow k
      exact a.trans (by unfold X;rw [show (4 : ℕ)=2^2 by decide,← pow_mul]
                        exact Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.succ_mul] at up
    rw [mem_Icc,pow_add]
    change X ≤ f i ∧ f i ≤ X*64
    unfold f
    rw [Nat.add_mul,Nat.add_mul,one_mul,mul_comm (X/p) p]
    omega
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    change (y%p + (X/p + 1 + i)*p)%p = y%p
    simp

/-- The count after arbitrary deletions is a translated sum whenever
the start realizes all the offsets. -/
lemma translate (k w y : ℕ) (f : ℕ → ℕ)
    (hy : ∀ p ∈ Nat.primesLE k, y ≡ f p [MOD p]) :
    let F (z : ℕ) := if z.Coprime k.factorial then 2 * Nat.log 2 k else 0
    ∑ z ∈ Ioc y (y+w), F z =
      ((Ioc 0 w).filter fun i => ∀ p ∈ Nat.primesLE k, ¬ p ∣ f p + i).card *
        (2 * Nat.log 2 k) := by
  intro F
  have test (i : ℕ) : (y+i).Coprime k.factorial ↔
      ∀ p ∈ Nat.primesLE k, ¬ p ∣ f p + i := by
    constructor
    · intro h p hp hdiv
      obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p,pr,((hy p hp).add_right i |>.dvd_iff dvd_rfl).mpr hdiv,pr.dvd_factorial.mpr le⟩) h
    · intro h
      by_contra hn
      obtain ⟨p,pr,div,fac⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      have hp := Nat.mem_primesLE.mpr ⟨pr.dvd_factorial.mp fac,pr⟩
      exact h p hp (((hy p hp).add_right i).dvd_iff dvd_rfl |>.mp div)
  have trans : (∑ i ∈ Ioc 0 w, F (y+i)) = ∑ z ∈ Ioc y (y+w), F z := by
    apply sum_bij (fun i _ => y+i)
    · intro i hi
      rw [mem_Ioc] at hi ⊢
      omega
    · intro i _ j _ eq
      omega
    · intro z hz
      rw [mem_Ioc] at hz
      exact ⟨z-y,mem_Ioc.mpr (by omega),by omega⟩
    · intros; rfl
  rw [← trans]
  simp only [F,test]
  rw [← sum_filter,sum_const,smul_eq_mul]

lemma realize (k : ℕ) (f : ℕ → ℕ) : ∃ y, ∀ p ∈ Nat.primesLE k, y ≡ f p [MOD p] := by
  obtain ⟨y,h⟩ := Nat.chineseRemainderOfFinset f (fun p => p) (Nat.primesLE k)
    (fun _ hp => (Nat.mem_primesLE.mp hp).2.ne_zero)
    (fun _ hp _ hq hne => (Nat.coprime_primes (Nat.mem_primesLE.mp hp).2
      (Nat.mem_primesLE.mp hq).2).mpr hne)
  exact ⟨y,h⟩

/-- Multiplicity of a residue class forces an absolute lower bound
without using any properties of the penalty function B. -/
lemma forced (k w : ℕ) (hk : 0 < k) (B : ℕ → ℕ) :
    let F (z : ℕ) := if z.Coprime k.factorial then 2 * Nat.log 2 k else 0
    (∑ x ∈ Icc (2^(5*k)) (2^(5*k+6)),
      (2 : ℕ) ^ (w + (∑ z ∈ Ioc x (x+w), B z) / (7*k) -
        (∑ z ∈ Ioc x (x+w), F z) / (7*k))) < 2^w →
    ∀ y : ℕ, (3*k+6)*(7*k) ≤ ∑ z ∈ Ioc y (y+w), F z := by
  intro F h y
  let d := (∑ z ∈ Ioc y (y+w), F z) / (7*k)
  let f := fun x => 2 ^ (w + (∑ z ∈ Ioc x (x+w), B z) / (7*k) -
        (∑ z ∈ Ioc x (x+w), F z) / (7*k))
  obtain ⟨S,sub,size,eq⟩ := copies k y
  have small : 2^(3*k+5+(w-d)) < (2 : ℕ)^w := by
    calc
      2^(3*k+5+(w-d)) = ∑ _x ∈ S, (2 : ℕ)^(w-d) := by
        rw [sum_const,smul_eq_mul,size,pow_add]
      _ ≤ ∑ x ∈ S, f x := by
        apply sum_le_sum
        intro x hx
        have e : (∑ z ∈ Ioc x (x+w), F z) = ∑ z ∈ Ioc y (y+w), F z :=
          periodic k w x y (eq x hx)
        unfold f d
        rw [e]
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (Nat.le_add_right _ _) _)
      _ ≤ ∑ x ∈ Icc (2^(5*k)) (2^(5*k+6)), f x :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ < _ := h
  have exp : 3*k+5+(w-d) < w := by
    by_contra! bad
    exact small.not_ge (Nat.pow_le_pow_right (by decide) bad)
  exact (Nat.le_div_iff_mul_le (show 0 < 7*k by omega)).mp (show 3*k+6 ≤ d by omega)

theorem necessary (h : OMA.R_CramerConjecture_cramer_conjecture_R3.H2) : H1 := by
  obtain ⟨a,ha,good⟩ := h
  refine ⟨a,ha,?_⟩
  filter_upwards [good,eventually_gt_atTop 0] with k h hk
  dsimp only at h
  intro f
  obtain ⟨y,hy⟩ := realize k f
  rw [← translate k (a*k^2) y f hy]
  exact forced k (a*k^2) hk _ h y

/-- The larger window need not be an exact multiple. -/
lemma amplify (F : ℕ → ℕ) (u v d n : ℕ) (hv : n*u ≤ v)
    (h : ∀ x, d ≤ ∑ z ∈ Ioc x (x+u), F z) (x : ℕ) :
    n*d ≤ ∑ z ∈ Ioc x (x+v), F z := by
  have exactTiles (m : ℕ) : m*d ≤ ∑ z ∈ Ioc x (x+m*u), F z := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,Nat.succ_mul,← add_assoc x (m*u) u,
        ← sum_Ioc_consecutive F (show x ≤ x+m*u by omega) (by omega : x+m*u ≤ x+m*u+u)]
      exact Nat.add_le_add ih (h (x+m*u))
  refine (exactTiles n).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _))
  exact Ioc_subset_Ioc le_rfl (Nat.add_le_add_left hv _)

/-- A margin of seven k beats both the length of the starting range
and the possible truncation of natural subtraction. -/
lemma budget (k w : ℕ) (hk : 4 ≤ k) (hw : 7*k ≤ w) (C D : ℕ → ℕ)
    (margin : ∀ x ∈ Icc (2^(5*k)) (2^(5*k+6)), C x + 7*k < D x) :
    (∑ x ∈ Icc (2^(5*k)) (2^(5*k+6)), 2^(w + C x - D x)) < (2 : ℕ)^w := by
  let I := Icc (2^(5*k)) (2^(5*k+6))
  have size : I.card ≤ 2^(5*k+6) := by
    unfold I
    rw [Nat.card_Icc]
    have pos : 0 < (2 : ℕ)^(5*k) := by positivity
    have nn := Nat.zero_le (2^(5*k+6))
    omega
  calc
    _ ≤ ∑ _x ∈ I, (2 : ℕ)^(w-7*k) := by
      apply sum_le_sum
      intro x hx
      have := margin x hx
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2^(5*k+6) * 2^(w-7*k) := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ size
    _ < _ := by
      rw [← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem main : H1 → H2 → OMA.R_CramerConjecture_cramer_conjecture_R3.H2 := by
  rintro ⟨a,ha,sieve⟩ moment
  obtain ⟨b,hb,hm⟩ := moment (64*a)
  refine ⟨b,by omega,?_⟩
  filter_upwards [sieve,hm,eventually_ge_atTop 4] with k hs he hk
  let w := b * k^2
  let P := (Ioc (2^(2*k+2)) (2^(3*k+4))).filter Nat.Prime
  let Q := (P ×ˢ P).image fun t => t.1 * t.2
  let F (z : ℕ) := if z.Coprime k.factorial then 2 * Nat.log 2 k else 0
  let B (z : ℕ) := if z ∈ Q then 7*k else 0
  let C (x : ℕ) := ((Ioc x (x+w)).filter fun z => z ∈ Q).card
  let D (x : ℕ) := (∑ z ∈ Ioc x (x+w), F z) / (7*k)
  let I := Icc (2^(5*k)) (2^(5*k+6))
  let R (x : ℕ) : ℚ :=
    ((C x).choose (32*k) : ℚ) / (max 1 ((D x).choose (32*k)) : ℕ)
  have hR : (2 : ℚ)^(8*k) * (∑ x ∈ I, R x) < 1 := he
  have wide : 64 * (a*k^2) ≤ w := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hb
  have hw : 7*k ≤ w := by
    have u : k ≤ k^2 := by nlinarith
    exact (show 7*k ≤ 64*(a*k^2) by
      have t := Nat.le_mul_of_pos_left (k^2) ha
      omega).trans wide
  have seed (y : ℕ) : (3*k+6)*(7*k) ≤ ∑ z ∈ Ioc y (y+a*k^2), F z := by
    have e := translate k (a*k^2) y (fun _ => y) (fun _ _ => Nat.ModEq.refl _)
    exact (hs (fun _ => y)).trans_eq e.symm
  have low (x : ℕ) : 128*k ≤ D x := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 7*k)).mpr
    exact (show 128*k*(7*k) ≤ 64*((3*k+6)*(7*k)) by nlinarith).trans
      (amplify F _ _ _ _ wide seed x)
  have iden (x : ℕ) : (∑ z ∈ Ioc x (x+w), B z) / (7*k) = C x := by
    unfold B C
    rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_div_cancel _ (by omega : 0 < 7*k)]
  apply budget k w hk hw (fun x => (∑ z ∈ Ioc x (x+w), B z) / (7*k)) D
  intro x hx
  rw [iden]
  apply gap _ _ _ (low x)
  have one : R x ≤ ∑ y ∈ I, R y :=
    single_le_sum (f := R) (fun y _ => by unfold R; positivity) hx
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left one (by positivity)) hR


end OMA.R_CramerConjecture_cramer_conjecture_R3_H2_R2
