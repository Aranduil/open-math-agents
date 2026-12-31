import OMAReductions.R_oeis_a337136_R2_H1_R2

-- Credit: @Aranduil
-- Source: https://oeis.org/A337136
-- The density question was posed by @PythonProgrammer77 in PR #418638.
-- The greedy rule follows the OEIS formalization by @mradon1337.
/-
Let m count the terms not divisible by three among the first i.
At least i - 4 - 5m windows of length five consist entirely of multiples
of three. On each such window write the last three terms as 3A, 3B, 3C.
They are chosen when three divides the preceding sum, so A < B < C ≤ i.
Each coordinate strictly increases with the window endpoint.

Put s = A+B. Even s forces C ≤ 2m by considering the m+1 eligible
numbers 6t+2 with 0 ≤ t ≤ m. Odd multiples of nine, together with s = 3,
account for at most i/9+2 windows. For every other odd s, either s
itself or 2s/3 is a smaller candidate coprime to three that must already
have appeared. Parity distinguishes these two cases, so the resulting
map is injective and contributes at most m windows. Thus i ≤ 8m+i/9+6.
-/
namespace FiveTermDensity
open Finset

/-- Endpoints of length-five windows avoiding all indices in B. -/
def windows (i : ℕ) (B : Finset ℕ) : Finset ℕ :=
  Icc 5 i \ (range 5).biUnion (fun d => B.image (· + d))

lemma clean {i j : ℕ} {B : Finset ℕ} (hj : j ∈ windows i B) :
    5 ≤ j ∧ j ≤ i ∧ ∀ d ≤ 4, j - d ∉ B := by
  obtain ⟨h,hh⟩ := mem_sdiff.mp hj
  obtain ⟨lo,hi⟩ := mem_Icc.mp h
  refine ⟨lo,hi,fun d hd bad => hh ?_⟩
  exact mem_biUnion.mpr ⟨d,mem_range.mpr (by omega),
    mem_image.mpr ⟨j-d,bad,by omega⟩⟩

lemma lower (i : ℕ) (B : Finset ℕ) :
    i ≤ (windows i B).card + 5 * B.card + 4 := by
  let U := (range 5).biUnion (fun d => B.image (· + d))
  have hu : U.card ≤ 5 * B.card := by
    calc
      _ ≤ ∑ d ∈ range 5, (B.image (· + d)).card := card_biUnion_le
      _ ≤ ∑ _d ∈ range 5, B.card := sum_le_sum (fun _ _ => card_image_le)
      _ = _ := by simp
  have sub : Icc 5 i ⊆ windows i B ∪ U := by
    intro x hx
    by_cases h : x ∈ U
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Icc] at this
  omega

/-- Odd s is retained unless it has a factor 3, in which case we
replace one such factor by 2. Parity recovers the choice. -/
def code (s : ℕ) : ℕ := if 3 ∣ s then 2 * (s / 3) else s

lemma decode {s t : ℕ} (hs : s % 2 = 1) (ht : t % 2 = 1)
    (e : code s = code t) : s = t := by
  unfold code at e
  split_ifs at e <;> omega

lemma count {i : ℕ} (hi : 100 ≤ i) (B : Finset ℕ) (a v s : ℕ → ℕ)
    (hv : StrictMonoOn v ↑(windows i B)) (hs : StrictMonoOn s ↑(windows i B))
    (bounds : ∀ j ∈ windows i B, 3 ≤ s j ∧ s j ≤ 2*i)
    (even : ∀ j ∈ windows i B, s j % 2 = 0 → 1 ≤ v j ∧ v j ≤ 2*B.card)
    (hit : ∀ j ∈ windows i B, 3 < s j → ¬9 ∣ s j → code (s j) ∈ B.image a) :
    i ≤ 10 * B.card := by
  let W := windows i B
  let E := W.filter (fun j => s j % 2 = 0)
  let R := W.filter (fun j => s j % 2 = 1 ∧ (s j = 3 ∨ 9 ∣ s j))
  let C := W.filter (fun j => s j % 2 = 1 ∧ 3 < s j ∧ ¬9 ∣ s j)
  have he : E.card ≤ 2*B.card := by
    have ub : E.card ≤ (Icc 1 (2 * B.card)).card := by
      refine card_le_card_of_injOn v ?_ (hv.injOn.mono (fun _ h => (mem_filter.mp h).1))
      intro j hj
      obtain ⟨hw,he⟩ := mem_filter.mp hj
      exact mem_Icc.mpr (even j hw he)
    rw [Nat.card_Icc] at ub
    omega
  have hr : R.card ≤ i/9+2 := by
    let f := fun j => if s j = 3 then 0 else s j / 18 + 1
    rw [← card_range (i/9+2)]
    refine card_le_card_of_injOn f ?_ ?_
    · intro j hj
      have := (bounds j (mem_filter.mp hj).1).2
      apply mem_range.mpr
      unfold f
      split <;> omega
    · intro j hj k hk eq
      obtain ⟨wj,oj,rj⟩ := mem_filter.mp hj
      obtain ⟨wk,ok,rk⟩ := mem_filter.mp hk
      apply hs.injOn wj wk
      unfold f at eq
      split_ifs at eq <;> omega
  have hc : C.card ≤ B.card := by
    refine le_trans (b := (B.image a).card) ?_ card_image_le
    refine card_le_card_of_injOn (fun j => code (s j)) ?_ ?_
    · intro j hj
      obtain ⟨hw,_,hl,hn⟩ := mem_filter.mp hj
      exact hit j hw hl hn
    · intro j hj k hk eq
      obtain ⟨wj,oj,_⟩ := mem_filter.mp hj
      obtain ⟨wk,ok,_⟩ := mem_filter.mp hk
      exact hs.injOn wj wk (decode oj ok eq)
  have sub : W ⊆ E ∪ R ∪ C := by
    intro j hj
    have := (bounds j hj).1
    simp only [E,R,C,mem_union,mem_filter,hj,true_and]
    omega
  have h₁ := (card_le_card sub).trans (card_union_le _ _)
  have h₂ := card_union_le E R
  have h₃ : i ≤ W.card + 5 * B.card + 4 := lower i B
  omega


/-- Only use the greedy property from index three on. No fixed values
at indices one and two are needed for the estimate. -/
def Greedy (a : ℕ → ℕ) : Prop :=
  ∀ j, 3 ≤ j → IsLeast {x : ℕ | 1 ≤ x ∧ (∀ t ∈ Ico 1 j, a t ≠ x) ∧
    Nat.gcd x (a (j-2) + a (j-1)) ≠ 1} (a j)

def marked (a : ℕ → ℕ) (j : ℕ) : Prop :=
  3 ≤ j ∧ 3 ∣ a j ∧ 3 ∣ a (j-2) + a (j-1)

def exceptions (a : ℕ → ℕ) (i : ℕ) :=
  (Icc 1 i).filter (fun j => ¬3 ∣ a j)

def mult (a : ℕ → ℕ) (j : ℕ) := a j / 3
def pair (a : ℕ → ℕ) (j : ℕ) := mult a (j-2) + mult a (j-1)

variable {a : ℕ → ℕ} {i j : ℕ}

lemma already (ha : Greedy a) (hj : 3 ≤ j) {d x : ℕ} (hd : 1 < d)
    (hx : 0 < x) (lt : x < a j) (dx : d ∣ x) (ds : d ∣ a (j-2) + a (j-1)) :
    ∃ k ∈ Ico 1 j, a k = x := by
  by_contra! h
  have hg : Nat.gcd x (a (j-2) + a (j-1)) ≠ 1 := by
    intro eq
    have := Nat.dvd_gcd dx ds
    rw [eq] at this
    exact hd.ne' (Nat.eq_one_of_dvd_one this)
  exact lt.not_ge ((ha j hj).2 ⟨hx,h,hg⟩)

lemma increasing (ha : Greedy a) {k : ℕ}
    (hj : marked a j) (hk : marked a k) (lt : j < k) :
    mult a j < mult a k := by
  have fresh := (ha k hk.1).1.2.1
  have ne := fresh j (mem_Ico.mpr ⟨by have := hj.1; omega,lt⟩)
  have h : a j < a k := by
    by_contra! h
    obtain ⟨u,hu,eq⟩ := already ha hj.1 (by decide : 1 < 3)
      (ha k hk.1).1.1 (lt_of_le_of_ne h (Ne.symm ne)) hk.2.1 hj.2.2
    exact fresh u (mem_Ico.mpr ⟨(mem_Ico.mp hu).1,(mem_Ico.mp hu).2.trans lt⟩) eq
  have := hj.2.1
  have := hk.2.1
  unfold mult
  omega

lemma limited (ha : Greedy a) (hj : marked a j) (le : j ≤ i) :
    mult a j ≤ i := by
  let g := fun t : ℕ => 3*t
  have sub : (Icc 1 (mult a j)).image g ⊆ (Icc 1 i).image a := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp ht
    unfold mult at hi
    have := hj.2.1
    unfold g
    by_cases eq : 3*t = a j
    · exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨by have := hj.1; omega,le⟩,eq.symm⟩
    obtain ⟨u,hu,e⟩ := already ha hj.1 (by decide : 1 < 3) (by omega : 0 < 3*t)
      (by omega) (by omega) hj.2.2
    exact mem_image.mpr ⟨u,mem_Icc.mpr ⟨(mem_Ico.mp hu).1,(mem_Ico.mp hu).2.le.trans le⟩,e⟩
  have ub := (card_le_card sub).trans card_image_le
  have inj : Function.Injective g := by intro x y h; unfold g at h; omega
  rw [card_image_of_injective _ inj,Nat.card_Icc,Nat.card_Icc] at ub
  omega

lemma blocks (hj : j ∈ windows i (exceptions a i)) :
    marked a j ∧ marked a (j-1) ∧ marked a (j-2) ∧
      a (j-2) + a (j-1) = 3 * pair a j := by
  obtain ⟨lo,hi,h⟩ := clean hj
  have d : ∀ t ≤ 4, 3 ∣ a (j-t) := by
    intro t ht
    by_contra bad
    exact h t ht (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,bad⟩)
  have h₀ : 3 ∣ a j := d 0 (by decide)
  have h₁ := d 1 (by decide)
  have h₂ := d 2 (by decide)
  have h₃ := d 3 (by decide)
  have h₄ := d 4 (by decide)
  simp only [marked,pair,mult, Nat.sub_sub]
  norm_num
  omega

lemma even_small (ha : Greedy a) (hj : j ∈ windows i (exceptions a i))
    (he : pair a j % 2 = 0) : mult a j ≤ 2*(exceptions a i).card := by
  obtain ⟨mj,_,_,sum⟩ := blocks hj
  let B := exceptions a i
  let f := fun t : ℕ => 6*t+2
  by_contra! h
  have far : 2*B.card < a j / 3 := h
  have sub : (range (B.card+1)).image f ⊆ B.image a := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    have := mem_range.mp ht
    unfold f
    obtain ⟨u,hu,eq⟩ := already ha mj.1 (by decide : 1 < 2)
      (by omega : 0 < 6*t+2) (by omega) (by omega) (by omega)
    have le := (clean hj).2.1
    refine mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨(mem_Ico.mp hu).1,(mem_Ico.mp hu).2.le.trans le⟩,?_⟩,eq⟩
    omega
  have ub := (card_le_card sub).trans card_image_le
  have inj : Function.Injective f := by intro x y heq; unfold f at heq; omega
  rw [card_image_of_injective _ inj,card_range] at ub
  omega

lemma earlier_code (ha : Greedy a) (hj : j ∈ windows i (exceptions a i))
    (large : 3 < pair a j) (rare : ¬9 ∣ pair a j) :
    code (pair a j) ∈ (exceptions a i).image a := by
  obtain ⟨mj,m₁,m₂,sum⟩ := blocks hj
  have lo := (clean hj).1
  have lt₁ := increasing ha m₂ m₁ (by omega)
  have lt₂ := increasing ha m₁ mj (by omega)
  have below : pair a j < a j := by
    unfold pair
    unfold mult at *
    omega
  have exists_d : ∃ d : ℕ, 1 < d ∧ d ∣ code (pair a j) ∧ d ∣ a (j-2)+a (j-1) := by
    rw [sum]
    unfold code
    split
    · refine ⟨pair a j / 3,by omega, dvd_mul_left _ _, 9, ?_⟩
      omega
    · exact ⟨pair a j,by omega,dvd_refl _,dvd_mul_left _ _⟩
  obtain ⟨d,hd,dx,ds⟩ := exists_d
  have basics : 0 < code (pair a j) ∧ code (pair a j) < a j ∧ ¬3 ∣ code (pair a j) := by
    unfold code
    split <;> omega
  obtain ⟨u,hu,eq⟩ := already ha mj.1 hd basics.1 basics.2.1 dx ds
  exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Ico.mp hu).1,
    (mem_Ico.mp hu).2.le.trans (clean hj).2.1⟩,by rw [eq]; exact basics.2.2⟩,eq⟩

theorem density (ha : Greedy a) (hi : 100 ≤ i) :
    i ≤ 10 * (exceptions a i).card := by
  apply count hi (exceptions a i) a (mult a) (pair a)
  · intro j hj k hk lt
    exact increasing ha (blocks hj).1 (blocks hk).1 lt
  · intro j hj k hk lt
    have lo := (clean hj).1
    obtain ⟨_,m₁,m₂,_⟩ := blocks hj
    obtain ⟨_,n₁,n₂,_⟩ := blocks hk
    exact Nat.add_lt_add (increasing ha m₂ n₂ (by omega)) (increasing ha m₁ n₁ (by omega))
  · intro j hj
    obtain ⟨lo,le,_⟩ := clean hj
    obtain ⟨mj,m₁,m₂,_⟩ := blocks hj
    have one : 1 ≤ mult a (j-2) := by
      have := m₂.2.1
      have := (ha (j-2) m₂.1).1.1
      unfold mult
      omega
    have := increasing ha m₂ m₁ (by omega)
    have := increasing ha m₁ mj (by omega)
    have := limited ha mj le
    unfold pair
    omega
  · intro j hj he
    refine ⟨?_,even_small ha hj he⟩
    have := (blocks hj).1.2.1
    have := (ha j (blocks hj).1.1).1.1
    unfold mult
    omega
  · exact fun _ hj => earlier_code ha hj

end FiveTermDensity

theorem OMA.solution : OMA.R_oeis_a337136_R2_H1_R2.H2 := by
  intro a ha
  exact ⟨100, fun _ hi => FiveTermDensity.density (a := a) ha.2.2 hi⟩
