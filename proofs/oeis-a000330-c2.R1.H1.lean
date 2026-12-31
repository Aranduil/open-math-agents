import OMAReductions.R_oeis_a000330_c2_R1

-- Step oeis-a000330-c2.R1.H1
-- Credit: @BAIPIAOKER

/-!
Write F(x) = 6 P(x), so 4 F(x) = (2x+1)³ - (2x+1). Over a prime
field of characteristic greater than three the collisions of X³-X lie
on a line and a conic. A parametrization through (1,0) bounds the
second moment of the fiber sizes by 2p+2. Hence the image occupies
more than half the field and two copies sum to the whole field.
A critical point can always be replaced by a regular preimage.

We work with the numerator throughout, including at 2 and 3. The
target 6z vanishes there and the derivative at zero is a unit.
-/

open Finset OMA.S_oeis_a000330_c2

private def num {R : Type*} [CommRing R] (x : R) := x * (x+1) * (2*x+1)
private def numDeriv {R : Type*} [CommRing R] (x : R) := 6*x^2+6*x+1
private def cub {K : Type*} [Field K] (x : K) := x^3-x

section Counts

variable {K : Type*} [Field K]

private def point (t : K) : K × K :=
  let y := -(2*t+1)/(t^2+t+1)
  (t*y+1, y)

private lemma onConic (h3 : (3 : K) ≠ 0) {x y : K} (hy : y ≠ 0)
    (h : x^2 + x*y + y^2 = 1) : ∃ t, point t = (x,y) := by
  let t := (x-1)/y
  have hx : x = t*y+1 := by rw [show t*y = x-1 from div_mul_cancel₀ _ hy]; ring
  have he : (t^2+t+1)*y = -(2*t+1) := by
    apply mul_left_cancel₀ hy
    rw [hx] at h
    linear_combination h
  have hd : t^2+t+1 ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at he
    apply h3
    linear_combination 4 * hz - (2*t+1) * he
  refine ⟨t, ?_⟩
  have hval : -(2*t+1)/(t^2+t+1) = y := (div_eq_iff hd).mpr (by rw [← he, mul_comm])
  simp only [point, hval, hx.symm]

variable [Fintype K] [DecidableEq K]

private def pairs (f : K → K) : Finset (K × K) :=
  (univ ×ˢ univ).filter fun u => f u.2 = f u.1

private lemma pairBound (h3 : (3 : K) ≠ 0) :
    (pairs (cub : K → K)).card ≤ 2 * Fintype.card K + 2 := by
  let D := univ.image fun x : K => (x,x)
  let C := univ.image (point : K → K × K)
  let E : Finset (K × K) := {(1,0),(-1,0)}
  have sub : pairs (cub : K → K) ⊆ D ∪ C ∪ E := by
    rintro ⟨x,y⟩ h
    have eq : cub y = cub x := (mem_filter.mp h).2
    by_cases he : x = y
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x, mem_univ _, by simp [he]⟩))
    have hc : x^2+x*y+y^2 = 1 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr he)
      unfold cub at eq
      linear_combination -eq
    by_cases hy : y = 0
    · subst y
      have hr : (x-1)*(x+1) = 0 := by linear_combination hc
      apply mem_union_right
      rcases mul_eq_zero.mp hr with h | h
      · simp [E, sub_eq_zero.mp h]
      · simp [E, eq_neg_of_add_eq_zero_left h]
    obtain ⟨t,ht⟩ := onConic h3 hy hc
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨t, mem_univ _, ht⟩))
  have hd : D.card ≤ Fintype.card K := card_image_le.trans (le_of_eq card_univ)
  have hc : C.card ≤ Fintype.card K := card_image_le.trans (le_of_eq card_univ)
  have he : E.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have h := (card_le_card sub).trans (card_union_le _ _)
  have h' := card_union_le D C
  omega

omit [Field K] in
private lemma secondMoment (f : K → K) :
    Fintype.card K ^ 2 ≤ (univ.image f).card * (pairs f).card := by
  let w := fun t => (univ.filter fun x => f x = t).card
  have hf : ∀ x ∈ univ, f x ∈ univ.image f := fun x hx => mem_image_of_mem f hx
  have hw : ∑ t ∈ univ.image f, w t = Fintype.card K := by
    simpa [w] using sum_fiberwise_of_maps_to hf (fun _ => 1 : K → ℕ)
  have hww : ∑ t ∈ univ.image f, w t ^ 2 = (pairs f).card := by
    rw [pairs, card_filter, sum_product]
    simp only [← card_filter]
    change _ = ∑ x, w (f x)
    rw [← sum_fiberwise_of_maps_to hf (fun x => w (f x))]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_const_nat (m := w t) (fun x hx => congrArg w (mem_filter.mp hx).2)]
    exact sq (w t)
  have bound := sq_sum_le_card_mul_sum_sq (s := univ.image f) (f := w)
  rw [hw, hww, Nat.cast_id] at bound
  exact bound

end Counts

private lemma twoCubes {p : ℕ} [Fact p.Prime] (ho : Odd p)
    (h3 : (3 : ZMod p) ≠ 0) (z : ZMod p) :
    ∃ x y : ZMod p, cub x + cub y = z := by
  let S := univ.image (cub : ZMod p → ZMod p)
  have large : p < 2 * S.card := by
    have h := (secondMoment (cub : ZMod p → ZMod p)).trans
      (Nat.mul_le_mul_left _ (pairBound h3))
    rw [ZMod.card] at h
    change p ^ 2 ≤ S.card * (2*p+2) at h
    by_contra! hs
    have hs' : 2 * S.card + 1 ≤ p := by
      obtain ⟨k,hk⟩ := ho
      omega
    nlinarith [Nat.mul_le_mul_right (p+1) hs']
  let T := S.image (fun v => z - v)
  have ht : T.card = S.card :=
    card_image_of_injective S (fun a b h => by change z-a = z-b at h; linear_combination -h)
  have nd : ¬ Disjoint S T := by
    intro h
    have hle := (S ∪ T).card_le_univ
    rw [card_union_of_disjoint h, ht, ZMod.card] at hle
    omega
  obtain ⟨a, ha, hat⟩ := not_disjoint_iff.mp nd
  obtain ⟨b, hb, hab⟩ := mem_image.mp hat
  obtain ⟨x, _, hx⟩ := mem_image.mp ha
  obtain ⟨y, _, hy⟩ := mem_image.mp hb
  refine ⟨x, y, ?_⟩
  rw [hx, hy, ← hab, sub_add_cancel]

private lemma regular {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) (x : K) :
    ∃ u, cub u = cub x ∧ 3*u^2-1 ≠ 0 := by
  by_cases h : 3*x^2-1 = 0
  · refine ⟨-2*x, ?_, ?_⟩
    · unfold cub
      linear_combination -3*x * h
    · intro h'
      apply h3
      linear_combination h' - 4 * h
  exact ⟨x,rfl,h⟩

private theorem base (p : ℕ) [Fact p.Prime] (z : ℤ) :
    ∃ x y : ZMod p, num x + num y = 6 * (z : ZMod p) ∧ numDeriv x ≠ 0 := by
  by_cases h6 : (6 : ZMod p) = 0
  · exact ⟨0,0, by simp [num, h6], by simp [numDeriv]⟩
  have hn : (2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2*3 by ring] at h6
    exact mul_ne_zero_iff.mp h6
  obtain ⟨h2,h3⟩ := hn
  have ho : Odd p := by
    apply (Fact.out : p.Prime).odd_of_ne_two
    intro he
    apply h2
    simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff 2 p).mpr (dvd_of_eq he)
  obtain ⟨x, y, hxy⟩ := twoCubes ho h3 (4 * (6 * (z : ZMod p)))
  obtain ⟨u, hu, hd⟩ := regular h3 x
  let a := (u-1)/2
  let b := (y-1)/2
  have h₁ : 2*a+1 = u := by unfold a; field_simp; ring
  have h₂ : 2*b+1 = y := by unfold b; field_simp; ring
  refine ⟨a,b,?_,?_⟩
  · rw [← hu, ← h₁, ← h₂] at hxy
    unfold cub at hxy
    unfold num
    apply mul_left_cancel₀ (mul_ne_zero h2 h2)
    linear_combination hxy
  · intro he
    apply hd
    rw [← h₁]
    unfold numDeriv at he
    linear_combination 2 * he

-- Correct one more digit in the first coordinate, keeping the derivative a unit.
private theorem liftPrime (p : ℕ) [Fact p.Prime] (z : ℤ) (k : ℕ) :
    ∃ x y : ℤ, (p : ℤ) ^ (k + 1) ∣ num x + num y - 6*z ∧
      numDeriv (x : ZMod p) ≠ 0 := by
  induction k with
  | zero =>
    obtain ⟨a, b, he, hd⟩ := base p z
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective b
    refine ⟨x, y, ?_, hd⟩
    rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd, num, num]
    push_cast
    exact sub_eq_zero.mpr he
  | succ k ih =>
    obtain ⟨x, y, ⟨r, hr⟩, hd⟩ := ih
    let q := (p : ℤ) ^ (k + 1)
    have hq : (q : ZMod p) = 0 := by
      simp [q, pow_succ]
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective (-(r : ZMod p) / numDeriv (x : ZMod p))
    have ht' : (t : ZMod p) * numDeriv (x : ZMod p) = -(r : ZMod p) := by
      rw [ht, div_mul_cancel₀ _ hd]
    refine ⟨x + q*t, y, ?_, by simpa only [Int.cast_add, Int.cast_mul, hq, zero_mul, add_zero] using hd⟩
    rw [show num (x + q*t) + num y - 6*z =
        q * (r + t*numDeriv x + q*t^2*(6*x+3+2*q*t)) by
          change num x + num y - 6*z = q*r at hr
          unfold num at hr ⊢
          unfold numDeriv
          linear_combination hr, pow_succ]
    apply mul_dvd_mul_left q
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold numDeriv at ht' ⊢
    push_cast
    rw [hq, ht']
    ring

private theorem representNum (m : ℕ) (z : ℤ) (hm : 0 < m) :
    ∃ x y : ZMod m, num x + num y = 6 * (z : ZMod m) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨0, 0, Subsingleton.elim _ _⟩
  | prime_pow p k hp hk =>
    let : Fact p.Prime := ⟨hp⟩
    obtain _ | k := k
    · omega
    obtain ⟨x, y, h, _⟩ := liftPrime p z k
    refine ⟨x, y, ?_⟩
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, num, num] at h
    push_cast at h
    exact sub_eq_zero.mp h
  | coprime m n hm' hn' h ih₁ ih₂ =>
    obtain ⟨a, b, hab⟩ := ih₁ (by omega)
    obtain ⟨c, d, hcd⟩ := ih₂ (by omega)
    let e := ZMod.chineseRemainder h
    refine ⟨e.symm (a, c), e.symm (b, d), e.injective ?_⟩
    simp only [num, map_add, map_mul, map_one, map_ofNat, map_intCast, e.apply_symm_apply]
    exact Prod.ext hab hcd

theorem OMA.solution : OMA.R_oeis_a000330_c2_R1.H1 := by
  intro m hm z
  obtain ⟨a, b, h⟩ := representNum (6*m) z (by positivity)
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective b
  refine ⟨x, y, Int.ModEq.mul_left_cancel' (by decide : (6 : ℤ) ≠ 0) ?_⟩
  rw [mul_add, OMA.R_oeis_a000330_c2_R1.six, OMA.R_oeis_a000330_c2_R1.six,
    show (6 : ℤ) * m = ((6*m : ℕ) : ℤ) by push_cast; rfl,
    ← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact h

