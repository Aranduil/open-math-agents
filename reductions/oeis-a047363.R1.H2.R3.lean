import OMAReductions.R_oeis_a047363_R1

-- Reduction of oeis-a047363.R1.H2
-- Credit: @Cube-Oakley
-- Builds on @kumagi's short-interval counting argument in oeis-a047363.R1.H2.R1.

/-!
A sparse count of prime powers with no arithmetic progression restriction.
Among inputs from 16 X^6 up to but excluding 17 X^6, at most 5 X^5 triples
are lost to proper powers for X sufficiently large, by the spacing theorem proved below.
The main term of the error comes from squares on the two shifted cubics.
Each bin of width X costs at most two squares per sign. The remaining
nonprime powers have exponent at least five, so their bases are at most
6 X^4. Proper prime powers in the input cost at most 5 X^3 more.
The density assertion H1 is the only remaining input.
-/

namespace OMA.R_oeis_a047363_R1_H2_R3
open Finset

/-- Simultaneous prime powers on arbitrarily large scales, with no prescribed progression. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → (∀ k : ℕ, 6*m ≠ k^3) →
    (m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5) →
    ∀ B : ℕ, ∃ X : ℕ, B < X ∧ ∃ s : Finset ℕ, 5*X^5 < s.card ∧
      ∀ n ∈ s, 16*X^6 ≤ n ∧ n < 17*X^6 ∧
        IsPrimePow n ∧ IsPrimePow (n^3 - 6*m) ∧ IsPrimePow (n^3 + 6*m)

/-- Three points on a common shifted cubic in this box span at least X horizontally. -/
def H2 : Prop :=
  ∀ X a b c u v w : ℕ, 0 < X → 16*X^6 ≤ a → a < b → b < c → c ≤ 17*X^6 →
    63*X^9 ≤ u → u ≤ v → v ≤ w → w ≤ 71*X^9 →
    v^2 + a^3 = u^2 + b^3 → w^2 + a^3 = u^2 + c^3 → X ≤ c - a

/-- Twice the signed area, times the product of the three ordinate sums. -/
lemma area_identity {a b c u v w : ℤ}
    (h₁ : v^2 + a^3 = u^2 + b^3) (h₂ : w^2 + a^3 = u^2 + c^3) :
    ((b-a)*(w-u) - (c-a)*(v-u)) * ((w+u)*(v+u)*(w+v)) =
      (b-a)*(c-a)*(c-b) * ((a+b+c)*(v+u)*(w+v) -
        (a^2+a*b+b^2)*(b^2+b*c+c^2)) := by
  have e₁ : (w-u)*(w+u) = (c-a)*(a^2+a*c+c^2) := by nlinarith
  have e₂ : (v-u)*(v+u) = (b-a)*(a^2+a*b+b^2) := by nlinarith
  have e₃ : (w-v)*(w+v) = (c-b)*(b^2+b*c+c^2) := by nlinarith
  linear_combination
    (b-a)*(v+u)*(w+v) * e₁ - (c-a)*(w+u)*(w+v) * e₂ -
    (b-a)*(c-a)*(a^2+a*b+b^2) * e₃

lemma quad_bound {X a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 17*X^6) :
    a^2 + a*b + b^2 ≤ 867*X^12 := by
  have : 0 ≤ b := ha.trans hab
  calc
    _ ≤ (17*X^6)^2 + (17*X^6)*(17*X^6) + (17*X^6)^2 := by
      have := hab.trans hb
      gcongr
    _ = _ := by ring

lemma area_bounds {X a b c u v w : ℤ}
    (hx : 0 < X) (ha : 16*X^6 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ 17*X^6)
    (hu : 63*X^9 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hw : w ≤ 71*X^9) :
    0 < (a+b+c)*(v+u)*(w+v) - (a^2+a*b+b^2)*(b^2+b*c+c^2) ∧
    (a+b+c)*(v+u)*(w+v) - (a^2+a*b+b^2)*(b^2+b*c+c^2) ≤ 1028364*X^24 ∧
    2000376*X^27 ≤ (w+u)*(v+u)*(w+v) := by
  have ha₀ : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb₀ := ha₀.trans hab
  have hc₀ := hb₀.trans hbc
  have hu₀ : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hv₀ := hu₀.trans_le huv
  have hw₀ := hv₀.trans_le hvw
  have h₁ : 48*X^6 ≤ a+b+c := by omega
  have h₂ : a+b+c ≤ 51*X^6 := by omega
  have h₃ : 126*X^9 ≤ v+u := by omega
  have h₄ : 126*X^9 ≤ w+v := by omega
  have h₅ : 126*X^9 ≤ w+u := by omega
  have h₆ : v+u ≤ 142*X^9 := by omega
  have h₇ : w+v ≤ 142*X^9 := by omega
  refine ⟨sub_pos.mpr ?_, ?_, ?_⟩
  · calc
      _ ≤ (867*X^12)*(867*X^12) :=
        mul_le_mul (quad_bound ha₀.le hab.le (by omega)) (quad_bound hb₀.le hbc.le hc)
          (by positivity) (by positivity)
      _ < (48*X^6)*(126*X^9)*(126*X^9) := by
        ring_nf
        have : 0 < X^24 := by positivity
        omega
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (a+b+c)*(v+u)*(w+v) := sub_le_self _ (by positivity)
      _ ≤ (51*X^6)*(142*X^9)*(142*X^9) := by gcongr
      _ = _ := by ring
  · calc
      _ = (126*X^9)*(126*X^9)*(126*X^9) := by ring
      _ ≤ _ := by gcongr

lemma area_spacing {X a b c u v w : ℤ}
    (hx : 0 < X) (ha : 16*X^6 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ 17*X^6)
    (hu : 63*X^9 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hw : w ≤ 71*X^9)
    (h₁ : v^2 + a^3 = u^2 + b^3) (h₂ : w^2 + a^3 = u^2 + c^3) :
    X + a ≤ c := by
  obtain ⟨hpos,hup,hden⟩ := area_bounds hx ha hab hbc hc hu huv hvw hw
  let D := (b-a)*(w-u) - (c-a)*(v-u)
  let M := (w+u)*(v+u)*(w+v)
  have he : D * M = _ := area_identity h₁ h₂
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hden
  have hba : 0 < b-a := by omega
  have hca : 0 < c-a := by omega
  have hcb : 0 < c-b := by omega
  have hD : 0 < D := by
    apply pos_of_mul_pos_left _ hM.le
    rw [he]
    exact mul_pos (by positivity) hpos
  by_contra! hshort
  have hb : (b-a)*(c-a)*(c-b) ≤ X^3 := by
    calc
      _ ≤ X*X*X := by gcongr <;> omega
      _ = _ := by ring
  have hsmall : D*M < M := by
    rw [he]
    calc
      _ ≤ X^3 * (1028364*X^24) := mul_le_mul hb hup hpos.le (by positivity)
      _ = 1028364*X^27 := by ring
      _ < 2000376*X^27 := mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ ≤ M := hden
  exact (not_lt_of_ge (le_mul_of_one_le_left hM.le (by omega))) hsmall

/-- The determinant is a strictly positive integer. With span below X it would be below one. -/
theorem spacing : H2 := by
  intro X a b c u v w hx ha hab hbc hc hu huv hvw hw h₁ h₂
  have h := area_spacing (X := (X : ℤ)) (a := a) (b := b) (c := c)
    (u := u) (v := v) (w := w) (by exact_mod_cast hx) (by exact_mod_cast ha)
    (by exact_mod_cast hab) (by exact_mod_cast hbc) (by exact_mod_cast hc)
    (by exact_mod_cast hu) (by exact_mod_cast huv) (by exact_mod_cast hvw)
    (by exact_mod_cast hw) (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea7571e907338703159cf4c458d34aef68f8213f/reductions/oeis-a047363.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @kumagi
lemma large_exponent {v D : ℕ} (hv : IsPrimePow v) (hnp : ¬v.Prime)
    (h : ∀ r : ℕ, r.Prime → r ≤ D → ∀ b : ℕ, v ≠ b^r) :
    ∃ p k : ℕ, 2 ≤ p ∧ D < k ∧ v = p^k := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff v).mp hv
  refine ⟨p, k, hp.two_le, ?_, rfl⟩
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hnp (by simpa only [pow_one] using hp)
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hk1
  by_contra! hle
  have hrD := (Nat.le_of_dvd hk hd).trans hle
  obtain ⟨t, ht⟩ := hd
  apply h r hr hrD (p^t)
  rw [ht, mul_comm, pow_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea7571e907338703159cf4c458d34aef68f8213f/reductions/oeis-a047363.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @kumagi
lemma power_separation {b j k : ℕ} (hb : 2 ≤ b) (h : b^k < 2*b^j) : k ≤ j := by
  by_contra! hkj
  have he := Nat.pow_le_pow_right (by omega : 0 < b) (show j+1 ≤ k by omega)
  rw [pow_succ, mul_comm] at he
  exact (Nat.not_lt.mpr ((Nat.mul_le_mul_right (b^j) hb).trans he)) h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ea7571e907338703159cf4c458d34aef68f8213f/reductions/oeis-a047363.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @kumagi
-- Adapted to require the exclusion of prime exponents strictly below D.
lemma count_errors {s : Finset ℕ} {D L : ℕ} (hD : 0 < D) (g : ℕ → ℕ)
    (hinj : Set.InjOn g ↑s)
    (hclose : ∀ i ∈ s, ∀ j ∈ s, g i < 2*g j)
    (hbound : ∀ i ∈ s, g i ≤ L^D)
    (hpow : ∀ i ∈ s, IsPrimePow (g i))
    (hex : ∀ i ∈ s, ∀ r : ℕ, r.Prime → r ≤ D-1 → ∀ b : ℕ, g i ≠ b^r) :
    (s.filter fun i => ¬ (g i).Prime).card ≤ L := by
  let t := s.filter fun i => ¬ (g i).Prime
  have he (i : ℕ) (hi : i ∈ t) : ∃ p k : ℕ, 2 ≤ p ∧ D-1 < k ∧ g i = p^k := by
    obtain ⟨h, h'⟩ := mem_filter.mp hi
    exact large_exponent (hpow i h) h' (hex i h)
  choose! p k hk using he
  have hs : t ⊆ s := filter_subset _ _
  have hb : Set.MapsTo p ↑t ↑(Icc 1 L) := by
    intro i hi
    obtain ⟨hp, hlt, hgi⟩ := hk i hi
    have hu := hbound i (hs hi)
    rw [hgi] at hu
    exact mem_Icc.mpr ⟨by omega, (Nat.pow_le_pow_iff_left hD.ne').mp
      ((Nat.pow_le_pow_right (by omega) (show D ≤ k i by omega)).trans hu)⟩
  have hpi : Set.InjOn p ↑t := by
    intro i hi j hj hij
    obtain ⟨hp, _, hgi⟩ := hk i hi
    obtain ⟨_, _, hgj⟩ := hk j hj
    rw [← hij] at hgj
    have hij' := hclose i (hs hi) j (hs hj)
    have hji' := hclose j (hs hj) i (hs hi)
    rw [hgi, hgj] at hij' hji'
    have hke := le_antisymm (power_separation hp hij') (power_separation hp hji')
    apply hinj (hs hi) (hs hj)
    rw [hgi, hgj, hke]
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card_of_injOn p hb hpi

lemma short_interval_card {t : Finset ℕ}
    (h : ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, a < b → b < c → False) :
    t.card ≤ 2 := by
  by_contra! ht
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp ht
  rcases lt_or_gt_of_ne hab with h1 | h1
  · rcases lt_or_gt_of_ne hbc with h2 | h2
    · exact h a ha b hb c hc h1 h2
    rcases lt_or_gt_of_ne hac with h3 | h3
    · exact h a ha c hc b hb h3 h2
    · exact h c hc a ha b hb h3 h1
  · rcases lt_or_gt_of_ne hac with h2 | h2
    · exact h b hb a ha c hc h1 h2
    rcases lt_or_gt_of_ne hbc with h3 | h3
    · exact h b hb c hc a ha h3 h2
    · exact h c hc b hb a ha h3 h1

lemma count_squares (sep : H2) {X : ℕ} (hx : 0 < X) (s : Finset ℕ)
    (f : ℕ → ℕ)
    (hs : ∀ i ∈ s, 16*X^6 ≤ i ∧ i < 17*X^6)
    (hb : ∀ i ∈ s, 4095*X^18 ≤ f i ∧ f i ≤ 4914*X^18)
    (hd : ∀ i ∈ s, ∀ j ∈ s, f j + i^3 = f i + j^3)
    (sq : ∀ i ∈ s, ∃ u : ℕ, f i = u^2) :
    s.card ≤ 2*X^5 := by
  choose! r hr using sq
  have hroot (i : ℕ) (hi : i ∈ s) : 63*X^9 ≤ r i ∧ r i ≤ 71*X^9 := by
    obtain ⟨h1,h2⟩ := hb i hi
    rw [hr i hi] at h1 h2
    constructor <;> apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp <;>
      rw [mul_pow, ← pow_mul] <;> norm_num <;> omega
  have mono (a : ℕ) (ha : a ∈ s) (b : ℕ) (hb' : b ∈ s) (h : a < b) : r a ≤ r b := by
    have hf := hd a ha b hb'
    rw [hr a ha, hr b hb'] at hf
    have := Nat.pow_le_pow_left h.le 3
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    omega
  let t := Ico (16*X^5) (17*X^5)
  have hm : Set.MapsTo (fun i => i / X) ↑s ↑t := by
    intro i hi
    obtain ⟨hl,hu⟩ := hs i hi
    rw [pow_succ X 5, ← Nat.mul_assoc] at hl hu
    exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hx).mpr hl, (Nat.div_lt_iff_lt_mul hx).mpr hu⟩
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _j ∈ t, 2 := by
      apply sum_le_sum
      intro k _
      apply short_interval_card
      intro a ha b hb' c hc hab hbc
      obtain ⟨ha,hka⟩ := mem_filter.mp ha
      obtain ⟨hb',_⟩ := mem_filter.mp hb'
      obtain ⟨hc,hkc⟩ := mem_filter.mp hc
      have h1 := hd a ha b hb'
      have h2 := hd a ha c hc
      rw [hr a ha, hr b hb'] at h1
      rw [hr a ha, hr c hc] at h2
      have hspan := sep X a b c (r a) (r b) (r c) hx (hs a ha).1 hab hbc
        (hs c hc).2.le (hroot a ha).1 (mono a ha b hb' hab)
        (mono b hb' c hc hbc) (hroot c hc).2 h1 h2
      have hl := (Nat.le_div_iff_mul_le hx).mp hka.ge
      have hu := (Nat.div_lt_iff_lt_mul hx).mp (Nat.lt_succ_of_le hkc.le)
      rw [Nat.succ_mul] at hu
      omega
    _ = _ := by simp only [sum_const, smul_eq_mul, t, Nat.card_Ico]; omega

lemma count_translate (sep : H2) {X : ℕ} (hx : 0 < X) {s : Finset ℕ} (f : ℕ → ℕ)
    (hs : ∀ i ∈ s, 16*X^6 ≤ i ∧ i < 17*X^6)
    (hb : ∀ i ∈ s, 4095*X^18 ≤ f i ∧ f i ≤ 4914*X^18)
    (hd : ∀ i ∈ s, ∀ j ∈ s, f j + i^3 = f i + j^3)
    (hp : ∀ i ∈ s, IsPrimePow (f i))
    (hc : ∀ i ∈ s, ∀ b : ℕ, f i ≠ b^3) :
    (s.filter (fun i => ¬ (f i).Prime)).card ≤ 2*X^5 + 6*X^4 := by
  classical
  let t := s.filter (fun i => ∃ a : ℕ, f i = a^2)
  have ht : t ⊆ s := filter_subset ..
  have hsq : t.card ≤ 2*X^5 := count_squares sep hx t f
    (fun i hi => hs i (ht hi)) (fun i hi => hb i (ht hi))
    (fun i hi j hj => hd i (ht hi) j (ht hj)) (fun _ h => (mem_filter.mp h).2)
  have hrest : ((s \ t).filter (fun i => ¬ (f i).Prime)).card ≤ 6*X^4 := by
    have sub : s \ t ⊆ s := sdiff_subset
    apply count_errors (by decide : 0 < 5) f
    · intro i hi j hj he
      have := hd i (sub hi) j (sub hj)
      exact Nat.pow_left_injective (by decide : 3 ≠ 0) (show i^3 = j^3 by omega)
    · intro i hi j hj
      have := (hb i (sub hi)).2
      have := (hb j (sub hj)).1
      have : 0 < X^18 := by positivity
      omega
    · intro i hi
      have := (hb i (sub hi)).2
      have := Nat.pow_le_pow_right hx (by decide : 18 ≤ 20)
      rw [mul_pow, ← pow_mul]
      norm_num
      omega
    · exact fun i hi => hp i (sub hi)
    · intro i hi r hr hd' b he
      have hr23 : r = 2 ∨ r = 3 := by
        have hl := hr.two_le
        have h4 : r ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hr
        omega
      rcases hr23 with rfl | rfl
      · exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨sub hi, b, he⟩)
      · exact hc i (sub hi) b he
  apply le_trans _ (Nat.add_le_add hsq hrest)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  obtain ⟨hi,hp'⟩ := mem_filter.mp hi
  by_cases h : i ∈ t
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,h⟩, hp'⟩)

lemma cube_gap {i d : ℕ} (hd : 0 < d) (hi : d < i) (b : ℕ) :
    i^3 - d ≠ b^3 ∧ i^3 + d ≠ b^3 := by
  have hi3 := Nat.le_self_pow (by decide : 3 ≠ 0) i
  rcases lt_trichotomy b i with h | rfl | h
  · obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    have hgap : b^3 + i ≤ i^3 := by
      rw [hq, Nat.succ_eq_add_one]
      ring_nf
      omega
    omega
  · omega
  · have hb := Nat.pow_le_pow_left (show i+1 ≤ b by omega) 3
    have : i^3 + i ≤ (i+1)^3 := by nlinarith
    omega

lemma box {X n d : ℕ} (hd : d < X)
    (hl : 16*X^6 ≤ n) (hu : n < 17*X^6) :
    d < n ∧ d < n^3 ∧ 4095*X^18 ≤ n^3-d ∧ n^3+d ≤ 4914*X^18 := by
  have hl' := Nat.pow_le_pow_left hl 3
  have hu' := Nat.pow_le_pow_left hu.le 3
  rw [mul_pow, ← pow_mul] at hl' hu'
  norm_num at hl' hu'
  have := Nat.le_self_pow (by decide : 6 ≠ 0) X
  have := Nat.le_self_pow (by decide : 18 ≠ 0) X
  omega

/-- Each square class costs two points per bin. Larger powers cost only O(X^4). -/
theorem exceptional (sep : H2) {X d : ℕ} (hX : 17 ≤ X) (hd : 0 < d) (hdx : d < X)
    (s : Finset ℕ) (hs : ∀ i ∈ s, 16*X^6 ≤ i ∧ i < 17*X^6)
    (hp : ∀ i ∈ s, IsPrimePow i ∧ IsPrimePow (i^3-d) ∧ IsPrimePow (i^3+d)) :
    ((s.filter fun i => ¬ i.Prime) ∪
      (s.filter fun i => ¬ (i^3-d).Prime) ∪
      (s.filter fun i => ¬ (i^3+d).Prime)).card ≤ 5*X^5 := by
  have hx : 0 < X := by omega
  have bounds (i : ℕ) (hi : i ∈ s) := box hdx (hs i hi).1 (hs i hi).2
  have h0 : (s.filter fun i => ¬ i.Prime).card ≤ 5*X^3 := by
    apply count_errors (by decide : 0 < 2) (fun i => i) (fun _ _ _ _ h => h)
    · intro i hi j hj
      have := (hs i hi).2
      have := (hs j hj).1
      omega
    · intro i hi
      have := (hs i hi).2
      rw [mul_pow, ← pow_mul]
      norm_num
      omega
    · exact fun i hi => (hp i hi).1
    · intro _ _ r hr hr1
      have := hr.two_le
      omega
  have hm : (s.filter fun i => ¬ (i^3-d).Prime).card ≤ 2*X^5 + 6*X^4 := by
    apply count_translate sep hx (fun i => i^3-d) hs
    · intro i hi
      have := bounds i hi
      omega
    · intro i hi j hj
      have := (bounds i hi).2.1
      have := (bounds j hj).2.1
      omega
    · exact fun i hi => (hp i hi).2.1
    · exact fun i hi b => (cube_gap hd (bounds i hi).1 b).1
  have hp' : (s.filter fun i => ¬ (i^3+d).Prime).card ≤ 2*X^5 + 6*X^4 := by
    apply count_translate sep hx (fun i => i^3+d) hs
    · intro i hi
      have := bounds i hi
      omega
    · intro i hi j hj
      omega
    · exact fun i hi => (hp i hi).2.2
    · exact fun i hi b => (cube_gap hd (bounds i hi).1 b).2
  have hpw : 17*X^4 ≤ X^5 := by
    rw [pow_succ' X 4]
    exact Nat.mul_le_mul_right _ hX
  have := Nat.pow_le_pow_right hx (by decide : 3 ≤ 4)
  apply (card_union_le _ _).trans
  exact (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h0 hm)) hp').trans (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a047363_R1.H2 := by
  intro density sep m hm hc hres
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨X,hX,s,hs,h⟩ := density m hm hc hres (B + 6*m + 17)
  have small := exceptional sep (by omega : 17 ≤ X) (by omega : 0 < 6*m)
    (by omega) s (fun i hi => ⟨(h i hi).1, (h i hi).2.1⟩) (fun i hi => (h i hi).2.2)
  obtain ⟨p,hp,ok⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt hs)
  simp only [mem_union, mem_filter, hp, true_and, not_or, not_not] at ok
  have hp' := h p hp
  have hb := box (by omega : 6*m < X) hp'.1 hp'.2.1
  have := Nat.le_self_pow (by decide : 6 ≠ 0) X
  exact ⟨p, ⟨ok.1.1, hb.2.1, ok.1.2, ok.2⟩, by omega⟩

end OMA.R_oeis_a047363_R1_H2_R3
