import OMAReductions.R_oeis_a138004_R2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Source: https://oeis.org/A138004
-- Uses @thehalvo's finite-field reduction R2. @perturbedmuffin's Dec 29
-- note suggested a character bound. Here an elementary second moment
-- suffices, with a stronger conclusion for every proper period.

/-!
For A in a field of size Q, count collisions (t+x)^d = (t+y)^d with
x,y in A. For each distinct x,y the quotient (t+x)/(t+y) injects the
admissible t into the nonidentity d-th roots. On the other hand if
ds=Q-1, there are at most s possible nonzero values. The uniform-period
hypothesis cuts that number down further for every translate by t in A.
-/

namespace OMA.R_oeis_a138004_R2_H2_R2

open Finset Polynomial

variable {F : Type*} [DecidableEq F]

private lemma collisionBound (A B : Finset F) (f : F → F) (hf : ∀ x ∈ A, f x ∈ B) :
    A.card^2 ≤ B.card * ∑ x ∈ A, ∑ y ∈ A, if f y = f x then 1 else 0 := by
  let w (b : F) := (A.filter fun x => f x = b).card
  have hw : (∑ b ∈ B, w b) = A.card := by
    simpa [w] using sum_fiberwise_of_maps_to hf (fun _ => 1 : F → ℕ)
  have he : (∑ b ∈ B, w b ^ 2) = ∑ x ∈ A, ∑ y ∈ A, if f y = f x then 1 else 0 := by
    simp only [← card_filter]
    change _ = ∑ x ∈ A, w (f x)
    rw [← sum_fiberwise_of_maps_to hf (fun x => w (f x))]
    refine sum_congr rfl fun b _ => ?_
    symm
    rw [sum_const_nat (m := w b) (fun x hx => congrArg w (mem_filter.mp hx).2)]
    exact (sq (w b)).symm
  have ht := sq_sum_le_card_mul_sum_sq (s := B) (f := w)
  rw [hw, he, Nat.cast_id] at ht
  exact ht

private lemma collisionInside (A B : Finset F) (f : F → F) {t : F} (ht : t ∈ A)
    (hf : ∀ x ∈ A.erase t, f x ∈ B) :
    B.card + (A.card-1)^2 ≤ B.card * ∑ x ∈ A, ∑ y ∈ A, if f y = f x then 1 else 0 := by
  have hb := collisionBound (A.erase t) B f hf
  rw [card_erase_of_mem ht] at hb
  refine (Nat.add_le_add_left hb B.card).trans ?_
  conv_lhs => lhs; rw [← mul_one B.card]
  rw [← mul_add, ← add_sum_erase A (fun x => ∑ y ∈ A, if f y = f x then (1:ℕ) else 0) ht]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add
  · have h := single_le_sum (f := fun y => if f y = f t then (1:ℕ) else 0)
      (fun _ _ => Nat.zero_le _) ht
    simpa using h
  · exact sum_le_sum fun _ _ => sum_le_sum_of_subset (erase_subset _ _)

variable [Field F] [Fintype F]

omit [DecidableEq F] in
private lemma rootCount {k : ℕ} (hk : k ∣ Fintype.card F - 1) :
    (nthRootsFinset k (1:F)).card = k := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card] at hg
  have ho : orderOf (g ^ (orderOf g / k)) = k :=
    orderOf_pow_orderOf_div (orderOf_pos g).ne' (by rwa [hg])
  have hu := IsPrimitiveRoot.orderOf (g ^ (orderOf g / k))
  rw [ho] at hu
  exact (hu.map_of_injective (f := Units.coeHom F) Units.val_injective).card_nthRootsFinset

private lemma ratioCount {x y : F} (hxy : x ≠ y) {d : ℕ} (hd : 0 < d)
    (hdv : d ∣ Fintype.card F - 1) :
    (∑ t : F, if (t+x)^d = (t+y)^d then (1:ℕ) else 0) ≤ d-1 := by
  let T := univ.filter (fun t : F => (t+x)^d = (t+y)^d)
  have hn (t : F) (ht : t ∈ T) : t+y ≠ 0 := by
    intro he
    have hh := (mem_filter.mp ht).2
    rw [he, zero_pow hd.ne'] at hh
    exact hxy (add_left_cancel ((eq_zero_of_pow_eq_zero hh).trans he.symm))
  have h1 : (1:F) ∈ nthRootsFinset d 1 := (mem_nthRootsFinset hd 1).mpr (one_pow _)
  rw [← card_filter]
  conv_rhs => rw [← rootCount (F := F) hdv, ← card_erase_of_mem h1]
  apply card_le_card_of_injOn (fun t => (t+x)/(t+y))
  · intro t ht
    apply mem_erase.mpr
    refine ⟨fun h => hxy (add_left_cancel ((div_eq_one_iff_eq (hn t ht)).mp h)), ?_⟩
    rw [mem_nthRootsFinset hd, div_pow, (mem_filter.mp ht).2, div_self (pow_ne_zero _ (hn t ht))]
  · intro t ht u hu h
    have hmul := (div_eq_div_iff (hn t ht) (hn u hu)).mp h
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hxy)
    linear_combination -hmul

private lemma totalBound (A : Finset F) {d : ℕ} (hd : 0 < d) (hdv : d ∣ Fintype.card F - 1) :
    (∑ t : F, ∑ x ∈ A, ∑ y ∈ A, if (t+y)^d = (t+x)^d then (1:ℕ) else 0) ≤
      A.card * (Fintype.card F + (A.card-1)*(d-1)) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul A _ _ ?_).trans (le_of_eq (smul_eq_mul _ _))
  intro x hx
  rw [sum_comm, ← add_sum_erase A _ hx]
  apply Nat.add_le_add
  · simp
  · have hle := sum_le_card_nsmul (A.erase x)
      (fun y => ∑ t : F, if (t+y)^d = (t+x)^d then (1:ℕ) else 0) (d-1)
      (fun _ hy => ratioCount (mem_erase.mp hy).1 hd hdv)
    simpa only [card_erase_of_mem hx, smul_eq_mul] using hle

private lemma unpack {k Q d s c : ℕ}
    (hk : 1 ≤ k) (hkQ : k ≤ Q) (hd : 1 ≤ d) (hs : 1 ≤ s) (hcs : c ≤ s)
    (he : d*s = Q-1)
    (h : k*(c+(k-1)^2)*s + (Q-k)*k^2*c ≤ k*(Q+(k-1)*(d-1))*c*s) :
    (s-c)*(k-1)^2 ≤ c*(s-1)*(Q-k) := by
  have h' : (c+(k-1)^2)*s + (Q-k)*k*c ≤ (Q+(k-1)*(d-1))*c*s := by
    refine Nat.le_of_mul_le_mul_left ?_ hk
    convert h using 1 <;> ring
  zify [hk, hkQ, hd, hs, hcs, show 1 ≤ Q by omega] at h' he ⊢
  linear_combination h' + (c*(k-1))*he

variable [CharP F 2]

-- If each nonzero power image of a translate by a member of A lies in
-- a set of c values, the collision count forces this bound on |A|.
private lemma imageBound (A : Finset F) (hA : 1 ≤ A.card)
    {d s c : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) (hcs : c ≤ s) (he : d*s = Fintype.card F-1)
    (hsmall : ∀ t ∈ A, ∃ B : Finset F, B.card = c ∧
      ∀ x ∈ A.erase t, (t+x)^d ∈ B) :
    (s-c)*(A.card-1)^2 ≤ c*(s-1)*(Fintype.card F-A.card) := by
  let E (t : F) := ∑ x ∈ A, ∑ y ∈ A, if (t+y)^d = (t+x)^d then (1:ℕ) else 0
  have hin : A.card*(c+(A.card-1)^2) ≤ (∑ t ∈ A, E t)*c := by
    rw [sum_mul, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨B, hB, hf⟩ := hsmall t ht
    have h := collisionInside A B (fun x => (t+x)^d) ht hf
    rw [hB, mul_comm c] at h
    exact h
  have hout : (Fintype.card F-A.card)*A.card^2 ≤ (∑ t ∈ Aᶜ, E t)*s := by
    rw [← card_compl, sum_mul, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun t ht => ?_
    have hf : ∀ x ∈ A, (t+x)^d ∈ nthRootsFinset s (1:F) := by
      intro x hx
      have hn : t+x ≠ 0 := fun hz => mem_compl.mp ht (CharTwo.add_eq_zero.mp hz ▸ hx)
      rw [mem_nthRootsFinset hs, ← pow_mul, he]
      exact FiniteField.pow_card_sub_one_eq_one _ hn
    have h := collisionBound A (nthRootsFinset s (1:F)) (fun x => (t+x)^d) hf
    rw [rootCount (by rw [← he]; exact dvd_mul_left _ _), mul_comm s] at h
    exact h
  have htot : (∑ t, E t) ≤ A.card*(Fintype.card F + (A.card-1)*(d-1)) :=
    totalBound A hd (by rw [← he]; exact dvd_mul_right _ _)
  apply unpack hA (card_le_univ A) hd hs hcs he
  refine (Nat.add_le_add (Nat.mul_le_mul_right s hin) (Nat.mul_le_mul_right c hout)).trans ?_
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right s (Nat.mul_le_mul_right c htot))
  rw [← sum_add_sum_compl A E]
  ring

omit [DecidableEq F] [Fintype F] [CharP F 2] in
private lemma translate {k m : ℕ} (hk : 0 < k)
    (hu : ∀ u : F, u ≠ 1 → u^k = 1 → orderOf (1+u) = m)
    {x t : F} (hx : x^k = 1) (ht : t^k = 1) (hne : x ≠ t) :
    orderOf ((t+x)/t) = m := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow hk.ne'] at ht
    exact zero_ne_one ht
  rw [add_div, div_self ht0]
  exact hu _ (mt (div_eq_one_iff_eq ht0).mp hne) (by rw [div_pow, hx, ht, div_one])

-- When all translates have full order, every nontrivial quotient of the
-- multiplicative group omits the class of t^d in this translate.
private lemma fullBound {k : ℕ} (hk : 0 < k) (hkv : k ∣ Fintype.card F-1)
    (hu : ∀ u : F, u ≠ 1 → u^k = 1 → orderOf (1+u) = Fintype.card F-1)
    {s : ℕ} (hs : 1 < s) (hdv : s ∣ Fintype.card F-1) :
    (k-1)^2 ≤ (s-1)^2 * (Fintype.card F-k) := by
  have hQ : 0 < Fintype.card F-1 := by
    have := Fintype.one_lt_card (α := F)
    omega
  obtain ⟨d, hsd⟩ := hdv
  have hd : 0 < d := Nat.pos_of_mul_pos_left (hsd ▸ hQ : 0 < s*d)
  have hlt : d < Fintype.card F-1 := by rw [hsd]; exact lt_mul_of_one_lt_left hd hs
  let A := nthRootsFinset k (1:F)
  have hA : A.card = k := rootCount hkv
  have hb := imageBound A (by omega) hd (by omega : 1 ≤ s)
    (show s-1 ≤ s by omega) (by rw [hsd, mul_comm])
  have hsmall : ∀ t ∈ A, ∃ B : Finset F, B.card = s-1 ∧ ∀ x ∈ A.erase t, (t+x)^d ∈ B := by
    intro t ht
    have ht' := (mem_nthRootsFinset hk 1).mp ht
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_pow hk.ne'] at ht'
      exact zero_ne_one ht'
    have hdroot (x : F) (hx : x ≠ 0) : x^d ∈ nthRootsFinset s (1:F) := by
      rw [mem_nthRootsFinset (by omega : 0 < s), ← pow_mul, mul_comm d s, ← hsd]
      exact FiniteField.pow_card_sub_one_eq_one _ hx
    refine ⟨(nthRootsFinset s 1).erase (t^d), ?_, ?_⟩
    · rw [card_erase_of_mem (hdroot t ht0), rootCount (by rw [hsd]; exact dvd_mul_right _ _)]
    · intro x hx
      obtain ⟨hne, hx⟩ := mem_erase.mp hx
      refine mem_erase.mpr ⟨?_, hdroot _ (mt CharTwo.add_eq_zero.mp hne.symm)⟩
      intro heq
      have hp : ((t+x)/t)^d = 1 := by rw [div_pow, heq, div_self (pow_ne_zero _ ht0)]
      have hdiv := orderOf_dvd_of_pow_eq_one hp
      rw [translate hk hu ((mem_nthRootsFinset hk 1).mp hx) ht' hne] at hdiv
      exact Nat.not_dvd_of_pos_of_lt hd hlt hdiv
  have h := hb hsmall
  rw [hA, show s-(s-1) = 1 by omega, one_mul, ← sq] at h
  exact h

-- A proper period forces every nonzero pair sum of A = {0} ∪ μ_k
-- into a single power fiber, even for the extra translate t = 0.
private lemma properBound {k m : ℕ} (hk : 0 < k) (hkm : k ∣ m)
    (hm : m ∣ Fintype.card F-1) (hml : m < Fintype.card F-1)
    (hu : ∀ u : F, u ≠ 1 → u^k = 1 → orderOf (1+u) = m) :
    k^2 + k + 1 ≤ Fintype.card F := by
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm (by omega)
  have hkv := dvd_trans hkm hm
  obtain ⟨s, he⟩ := hm
  have hs : 1 < s := by
    by_contra h
    have : m*s ≤ m := by simpa using Nat.mul_le_mul_left m (show s ≤ 1 by omega)
    omega
  let A := insert 0 (nthRootsFinset k (1:F))
  have hnz : (0:F) ∉ nthRootsFinset k 1 := by
    rw [mem_nthRootsFinset hk, zero_pow hk.ne']
    exact zero_ne_one
  have hA : A.card = k+1 := by
    rw [show A = insert 0 (nthRootsFinset k (1:F)) from rfl, card_insert_of_notMem hnz, rootCount hkv]
  have ha {x : F} (hx : x ∈ nthRootsFinset k 1) : x^m = 1 := by
    obtain ⟨j, hj⟩ := hkm
    rw [hj, pow_mul, (mem_nthRootsFinset hk 1).mp hx, one_pow]
  have hsmall : ∀ t ∈ A, ∃ B : Finset F, B.card = 1 ∧ ∀ x ∈ A.erase t, (t+x)^m ∈ B := by
    intro t ht
    refine ⟨{1}, card_singleton _, ?_⟩
    intro x hx₀
    obtain ⟨hne,hx⟩ := mem_erase.mp hx₀
    rw [mem_singleton]
    rcases mem_insert.mp ht with rfl | ht
    · rw [zero_add]
      exact ha ((mem_insert.mp hx).resolve_left hne)
    rcases mem_insert.mp hx with rfl | hx
    · rw [add_zero]
      exact ha ht
    have hh := translate hk hu ((mem_nthRootsFinset hk 1).mp hx)
      ((mem_nthRootsFinset hk 1).mp ht) hne
    have hpow := pow_orderOf_eq_one ((t+x)/t)
    rw [hh, div_pow, ha ht, div_one] at hpow
    exact hpow
  have h := imageBound A (by omega) hmpos hs.le hs.le he.symm hsmall
  have hle := card_le_univ A
  rw [hA, Nat.add_sub_cancel, one_mul] at h
  have hh := Nat.le_of_mul_le_mul_left h (by omega : 0 < s-1)
  omega

/-- At full period, even the smallest nontrivial quotient must have
enough classes. The bound applies to every divisor of the group order. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → Odd p → Odd q →
    let r := orderOf (2 : ZMod p)
    orderOf (2 : ZMod q) = r → Odd r → (∀ e : ℕ, 2 ≤ e → ¬ (2^e-1) ∣ p*q) →
    p*q ∣ 2^r-1 →
    (∀ s : ℕ, 1 < s → s ∣ 2^r-1 → (p*q-1)^2 ≤ (s-1)^2 * (2^r-p*q)) →
    (∀ u : GaloisField 2 r, u ≠ 1 → u^p = 1 ∨ u^q = 1 → orderOf (1+u) = 2^r-1) →
    ∃ b : GaloisField 2 r, b ≠ 1 ∧ b^(p*q) = 1 ∧ orderOf (1+b) ≠ 2^r-1

/-- At proper period, the whole width has to be below the square root
of the field size. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → Odd p → Odd q →
    let r := orderOf (2 : ZMod p)
    orderOf (2 : ZMod q) = r → Odd r → (∀ e : ℕ, 2 ≤ e → ¬ (2^e-1) ∣ p*q) →
    (p*q)^2 + p*q + 1 ≤ 2^r →
    ∀ m : ℕ, p*q ∣ m → m ∣ 2^r-1 → m < 2^r-1 →
    (∀ u : GaloisField 2 r, u ≠ 1 → u^p = 1 ∨ u^q = 1 → orderOf (1+u) = m) →
    ∃ b : GaloisField 2 r, b ≠ 1 ∧ b^(p*q) = 1 ∧ orderOf (1+b) ≠ m

theorem main : H1 → H2 → OMA.R_oeis_a138004_R2.H2 := by
  classical
  intro h1 h2 p q hp hq hpq hpo hqo r heq hr hn m hkm hm hroots
  by_contra hw
  have hu : ∀ u : GaloisField 2 r, u ≠ 1 → u^(p*q) = 1 → orderOf (1+u) = m :=
    fun u hne ht => by_contra fun h => hw ⟨u, hne, ht, h⟩
  let _ := Fintype.ofFinite (GaloisField 2 r)
  have hF : Fintype.card (GaloisField 2 r) = 2^r := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 r hr.pos.ne']
  have hk := Nat.mul_pos hp.pos hq.pos
  have hQ : 0 < 2^r-1 := by
    have := Fintype.one_lt_card (α := GaloisField 2 r)
    omega
  rcases (Nat.le_of_dvd hQ hm).eq_or_lt with he | hl
  · subst m
    apply hw
    apply h1 p q hp hq hpq hpo hqo heq hr hn hkm _ hroots
    intro s hs hsd
    rw [← hF] at hu hkm hsd ⊢
    exact fullBound hk hkm hu hs hsd
  · have hb : (p*q)^2 + p*q + 1 ≤ 2^r := by
      rw [← hF] at hm hl ⊢
      exact properBound hk hkm hm hl hu
    exact hw (h2 p q hp hq hpq hpo hqo heq hr hn hb m hkm hm hl hroots)

end OMA.R_oeis_a138004_R2_H2_R2
