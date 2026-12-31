import OMAStatements.S_oeis_a341883

/-!
来源 https://oeis.org/A341883 以及 https://oeis.org/A339506 和 https://oeis.org/A249876。
以下下标从 0 开始。令 F(j) 为稳定后的第 j 项，B 为网格最右端。

若 F(2B) > 2((2B)^3+1)+1，前 (2B)^3+1 个目标数只能用前 2B 项表示。
有序三元组最多有 (2B)^3 个，故至少一个目标数无法表示。

为证明这个不等式，逆向追踪各次筛除的下标。第 j 个步长至多是 F(j)，
而且对 j ≤ B 会用到 j 次。只保留 F(j) ≤ B 的因子，得到增长率下界
∏ (1+1/F(j))^j。下文用整数区间计算证明此积大于 16 B²+1。

网格记录每一代不超过各端点的项数。小步长在打包的自然数上精确执行。
对其余步长，按网格区间累计个数，把它们分别放到左右端点，给出乘积的
上下界。每个检查点均由内核从上一个状态重新计算，末态还需满足稳定条件。
-/

namespace OMA.S_oeis_a341883

theorem rounds_le (a : ℕ → ℕ) (s r i : ℕ) :
    ∃ j ≥ i, sieveRounds a s r i = a j := by
  induction r generalizing a s with
  | zero => exact ⟨i, le_rfl, rfl⟩
  | succ r ih =>
    obtain ⟨j, hj, he⟩ := ih (deleteEvery a (a s)) (s+1)
    exact ⟨j + j / (a s - 1), hj.trans (Nat.le_add_right _ _), he⟩

theorem gen_bound (g i : ℕ) : i + 1 ≤ generation g i := by
  induction g generalizing i with
  | zero => exact le_rfl
  | succ g ih =>
    simp only [generation]
    obtain ⟨j, hj, he⟩ := rounds_le (generation g) (g+1) (i+1) i
    rw [he]
    exact le_trans (by omega : i+1 ≤ j+1) (ih j)

theorem rounds_fixed (a : ℕ → ℕ) (ha : ∀ j, j + 1 ≤ a j)
    (s r i : ℕ) (hi : i < s) : sieveRounds a s r i = a i := by
  induction r generalizing a s with
  | zero => rfl
  | succ r ih =>
    rw [sieveRounds, ih _ _ (s+1) (by omega)]
    · have hs := ha s
      simp [deleteEvery, Nat.div_eq_of_lt (show i < a s - 1 by omega)]
    · intro j
      unfold deleteEvery
      exact le_trans (Nat.succ_le_succ (Nat.le_add_right j (j / (a s - 1)))) (ha _)

def finalTerm (i : ℕ) : ℕ := generation i i

theorem stable (g i : ℕ) (hi : i ≤ g) : generation g i = finalTerm i := by
  induction g, hi using Nat.le_induction with
  | base => rfl
  | succ g h ih =>
    simp only [generation]
    rw [rounds_fixed _ (gen_bound g) (g+1) (i+1) i (by omega), ih]

theorem nested {g h : ℕ} (hgh : g ≤ h) :
    Set.range (generation h) ⊆ Set.range (generation g) := by
  induction h, hgh using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ h _ ih =>
    rintro _ ⟨i, rfl⟩
    apply ih
    simp only [generation]
    obtain ⟨j, _, he⟩ := rounds_le (generation h) (h+1) (i+1) i
    exact ⟨j, he.symm⟩

theorem survives_iff (x : ℕ) : Survives x ↔ ∃ i < x, finalTerm i = x := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h x
    have hb := gen_bound x i
    exact ⟨i, by omega, (stable x i (by omega)).symm.trans hi⟩
  · rintro ⟨i, _, rfl⟩ g
    exact nested (le_max_left g i) ⟨i, stable _ _ (le_max_right g i)⟩

/-- A common prefix of the sequence after a longer run. -/
theorem extend_rounds (a : ℕ → ℕ) (ha : ∀ j, j + 1 ≤ a j)
    (s r t i : ℕ) (hi : i < s+r) :
    sieveRounds a s (r+t) i = sieveRounds a s r i := by
  induction r generalizing a s with
  | zero =>
    simp only [zero_add, sieveRounds]
    exact rounds_fixed a ha s t i (by omega)
  | succ r ih =>
    rw [Nat.succ_add, sieveRounds, sieveRounds]
    apply ih _ _ _ (by omega)
    intro j
    exact le_trans (Nat.succ_le_succ (Nat.le_add_right j (j / (a s - 1)))) (ha _)

/-- Every deleted sequence has an increasing and superadditive index map. -/
def Good (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ a 0 = 1 ∧ ∀ i j, a i + a j ≤ a (i+j) + 1

theorem delete_good {a : ℕ → ℕ} (ha : Good a) (k : ℕ) :
    Good (deleteEvery a k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact ha.1 (Nat.add_lt_add_of_lt_of_le hij (Nat.div_le_div_right hij.le))
  · simpa [deleteEvery] using ha.2.1
  · intro i j
    unfold deleteEvery
    refine (ha.2.2 _ _).trans (Nat.add_le_add_right (ha.1.monotone ?_) _)
    rw [add_add_add_comm]
    apply Nat.add_le_add_left
    by_cases hk : k - 1 = 0
    · simp [hk]
    · apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hk)).2
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

theorem rounds_good {a : ℕ → ℕ} (ha : Good a) (s r : ℕ) :
    Good (sieveRounds a s r) := by
  induction r generalizing a s with
  | zero => exact ha
  | succ r ih => exact ih (delete_good ha _) _

theorem gen_good (g : ℕ) : Good (generation g) := by
  induction g with
  | zero =>
    simp only [generation, Good]
    exact ⟨fun _ _ h => Nat.succ_lt_succ h, trivial, fun i j => by omega⟩
  | succ g ih =>
    have align (r i : ℕ) (h : i+1 ≤ r) :
        generation (g+1) i = sieveRounds (generation g) (g+1) r i := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (extend_rounds _ (gen_bound g) (g+1) (i+1) t i (by omega)).symm
    refine ⟨?_, (rounds_good ih (g+1) 1).2.1, ?_⟩
    · intro i j hij
      rw [align (j+1) i (by omega), align (j+1) j le_rfl]
      exact (rounds_good ih _ _).1 hij
    · intro i j
      rw [align (i+j+1) i (by omega), align (i+j+1) j (by omega),
        align (i+j+1) (i+j) le_rfl]
      exact (rounds_good ih _ _).2.2 _ _

theorem final_good : Good finalTerm := by
  refine ⟨?_, rfl, ?_⟩
  · intro i j h
    rw [← stable j i h.le, ← stable j j le_rfl]
    exact (gen_good j).1 h
  · intro i j
    rw [← stable (i+j) i (by omega), ← stable (i+j) j (by omega),
      ← stable (i+j) (i+j) le_rfl]
    exact (gen_good _).2.2 i j

/-- Prefix length after removing every kth element. -/
def shrink (k n : ℕ) := n - n / k

theorem shrink_spec {k : ℕ} (hk : 2 ≤ k) (n i : ℕ) :
    i + i / (k-1) < n ↔ i < shrink k n := by
  have hp : 0 < k-1 := by omega
  have hm := Nat.div_mul_le_self n k
  have hu := Nat.mod_lt n (show 0 < k by omega)
  have he := Nat.mod_add_div n k
  rw [mul_comm k] at he
  have hd : n / k * (k-1) ≤ shrink k n := by
    unfold shrink
    rw [Nat.mul_sub, mul_one]
    omega
  have hu' : shrink k n ≤ (n / k + 1) * (k-1) := by
    unfold shrink
    rw [Nat.add_mul, one_mul, Nat.mul_sub, mul_one]
    omega
  constructor
  · intro h
    by_contra! hi
    have hl := (Nat.le_div_iff_mul_le hp).2 (hd.trans hi)
    unfold shrink at hi
    omega
  · intro hi
    have hl := (Nat.div_lt_iff_lt_mul hp).2 (hi.trans_le hu')
    unfold shrink at hi
    omega

def rankAfter : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
  | _, _, 0, n => n
  | a, s, r+1, n =>
    rankAfter (deleteEvery a (a s)) (s+1) r (shrink (a s) n)

theorem rankAfter_spec {a : ℕ → ℕ} (ha : ∀ j, j+1 ≤ a j)
    {s : ℕ} (hs : 1 ≤ s) (r x n : ℕ) (hn : ∀ i, a i ≤ x ↔ i < n) (i : ℕ) :
    sieveRounds a s r i ≤ x ↔ i < rankAfter a s r n := by
  induction r generalizing a s n with
  | zero => exact hn i
  | succ r ih =>
    rw [sieveRounds, rankAfter]
    refine ih ?_ (by omega) _ ?_
    · intro j
      exact le_trans (Nat.succ_le_succ (Nat.le_add_right j (j / (a s - 1)))) (ha _)
    · intro j
      unfold deleteEvery
      rw [hn]
      exact shrink_spec (by have := ha s; omega) _ _

def rankGen : ℕ → ℕ → ℕ
  | 0, x => x
  | g+1, x => rankAfter (generation g) (g+1) (x+1) (rankGen g x)

theorem rankGen_spec (g x i : ℕ) : generation g i ≤ x ↔ i < rankGen g x := by
  induction g generalizing i with
  | zero => exact Nat.succ_le_iff
  | succ g ih =>
    have he := rankAfter_spec (gen_bound g) (Nat.succ_pos g) (x+1) x _ ih i
    rw [rankGen, ← he]
    by_cases hi : i ≤ x
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_succ hi)
      change x + 1 = (i+1) + t at ht
      rw [ht, extend_rounds _ (gen_bound g) (g+1) (i+1) t i (by omega)]
      exact Iff.rfl
    · obtain ⟨j, hj, hj'⟩ := rounds_le (generation g) (g+1) (x+1) i
      rw [hj']
      have := gen_bound g j
      have := gen_bound (g+1) i
      omega

def countFinal (x : ℕ) := rankGen x x

theorem countFinal_spec (x i : ℕ) : finalTerm i ≤ x ↔ i < countFinal x := by
  unfold countFinal
  rw [← rankGen_spec]
  by_cases h : i ≤ x
  · rw [stable x i h]
  · have hi : i+1 ≤ finalTerm i := gen_bound i i
    have := gen_bound x i
    omega

theorem generation_mono (g i : ℕ) : generation g i ≤ generation (g+1) i := by
  obtain ⟨j, hj, he⟩ := rounds_le (generation g) (g+1) (i+1) i
  exact ((gen_good g).1.monotone hj).trans_eq he.symm

theorem rounds_prefix {a : ℕ → ℕ} (ha : Good a) (s r i : ℕ) (hi : i+1 < a s) :
    sieveRounds a s r i = a i := by
  induction r generalizing a s with
  | zero => rfl
  | succ r ih =>
    have hb : a s < deleteEvery a (a s) (s+1) :=
      ha.1 (lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.le_add_right _ _))
    rw [sieveRounds, ih (delete_good ha _) _ (hi.trans hb)]
    simp [deleteEvery, Nat.div_eq_of_lt (show i < a s - 1 by omega)]

theorem fast_stable (g i : ℕ) (hi : i+1 < generation g (g+1)) :
    finalTerm i = generation g i := by
  have aux (h : ℕ) (hh : g ≤ h) :
      generation h i = generation g i ∧ i+1 < generation h (h+1) := by
    induction h, hh using Nat.le_induction with
    | base => exact ⟨rfl, hi⟩
    | succ h _ ih =>
      refine ⟨(rounds_prefix (gen_good h) (h+1) (i+1) i ih.2).trans ih.1, ?_⟩
      exact (ih.2.trans_le (generation_mono h _)).trans
        ((gen_good (h+1)).1 (Nat.lt_succ_self _))
  exact (stable (max g i) i (le_max_right _ _)).symm.trans (aux _ (le_max_left _ _)).1

theorem fast_count (g x : ℕ) (h : rankGen g x < generation g (g+1)) :
    countFinal x = rankGen g x := by
  have aux (i : ℕ) : i < countFinal x ↔ i < rankGen g x := by
    rw [← countFinal_spec, ← rankGen_spec]
    constructor
    · intro hi
      have hm : Monotone (fun j => generation j i) :=
        monotone_nat_of_le_succ (fun j => generation_mono j i)
      exact (hm (le_max_left g i)).trans
        ((stable _ _ (le_max_right g i)).le.trans hi)
    · intro hi
      have hb := (rankGen_spec _ _ _).1 hi
      rwa [fast_stable g i (by omega)]
  have := aux (countFinal x)
  have := aux (rankGen g x)
  omega

theorem gen_le_final (g i : ℕ) : generation g i ≤ finalTerm i := by
  have hm : Monotone (fun j => generation j i) :=
    monotone_nat_of_le_succ (fun j => generation_mono j i)
  exact (hm (le_max_left g i)).trans_eq (stable _ _ (le_max_right g i))

theorem rounds_upper (g r j : ℕ) :
    sieveRounds (generation g) (g+1) r j ≤ finalTerm j := by
  refine le_trans ?_ (gen_le_final (g+1) j)
  simp only [generation]
  rcases le_total (j+1) r with h|h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (extend_rounds _ (gen_bound g) (g+1) (j+1) t j (by omega)).le
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
    rw [ht]
    suffices ∀ (a : ℕ → ℕ) (s : ℕ), Good a →
        sieveRounds a s r j ≤ sieveRounds a s (r+t) j from this _ _ (gen_good g)
    intro a s ha
    clear h ht
    induction r generalizing a s with
    | zero =>
      obtain ⟨k, hk, he⟩ := rounds_le a s t j
      rw [zero_add, he, sieveRounds]
      exact ha.1.monotone hk
    | succ r ih =>
      rw [Nat.succ_add, sieveRounds, sieveRounds]
      exact ih _ _ (delete_good ha _)

noncomputable def gain (B j : ℕ) : ℚ :=
  if finalTerm j ≤ B then 1 + 1 / (finalTerm j : ℚ) else 1

theorem gain_ge (B j : ℕ) : 1 ≤ gain B j := by
  unfold gain
  split
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_rfl

theorem one_stride (B s k i : ℕ) (h2 : 2 ≤ k) (hk : k ≤ finalTerm s) :
    gain B s * ((i : ℚ) - B) ≤ (↑(i + i/(k-1) : ℕ) : ℚ) - B := by
  unfold gain
  push_cast
  split
  next h =>
    have hf : 0 < finalTerm s := lt_of_lt_of_le (Nat.succ_pos s) (gen_bound s s)
    · have hm := Nat.mod_lt i (show 0 < k-1 by omega)
      have hd := Nat.mod_add_div i (k-1)
      have hl := Nat.mul_le_mul_right (i/(k-1)) (show k-1 ≤ finalTerm s by omega)
      have hn : i ≤ B + finalTerm s * (i/(k-1)) := by omega
      have hc : (i : ℚ) ≤ B + (finalTerm s : ℚ) * ↑(i/(k-1) : ℕ) := by exact_mod_cast hn
      have hp : 0 < (finalTerm s : ℚ) := by exact_mod_cast hf
      have hu : (finalTerm s : ℚ)⁻¹ * (i - (B : ℚ)) ≤ ↑(i/(k-1) : ℕ) :=
        (inv_mul_le_iff₀ hp).2 (by linarith)
      rw [add_mul, one_mul, one_div]
      linarith
  next => simp

theorem expand_rounds (B : ℕ) (a : ℕ → ℕ) (s r i : ℕ)
    (ha : Good a) (hs : 1 ≤ s)
    (hu : ∀ j, sieveRounds a s r j ≤ finalTerm j) :
    ∃ j ≥ i, sieveRounds a s r i = a j ∧
      (∏ t ∈ Finset.range r, gain B (s+t)) * ((i : ℚ) - B) ≤ (j : ℚ) - B := by
  induction r generalizing a s with
  | zero => exact ⟨i, le_rfl, rfl, by simp⟩
  | succ r ih =>
    obtain ⟨j,hj,he,hg⟩ := ih (deleteEvery a (a s)) (s+1) (delete_good ha _)
      (by omega) hu
    refine ⟨j + j/(a s - 1), hj.trans (Nat.le_add_right _ _), he, ?_⟩
    have hk : a s ≤ finalTerm s := by
      obtain ⟨z,hz,hze⟩ := rounds_le a s (r+1) s
      exact (ha.1.monotone hz).trans (hze.ge.trans (hu _))
    have h2 : 2 ≤ a s := by
      have hh := ha.1 (show 0 < s by omega)
      rw [ha.2.1] at hh
      omega
    have hp : 0 ≤ gain B s := le_trans zero_le_one (gain_ge _ _)
    rw [Finset.prod_range_succ', Nat.add_zero, mul_comm _ (gain B s), mul_assoc]
    have eq : (∏ t ∈ Finset.range r, gain B (s+(t+1))) =
        ∏ t ∈ Finset.range r, gain B (s+1+t) :=
      Finset.prod_congr rfl (fun t _ => congrArg (gain B) (by omega))
    rw [eq]
    exact (mul_le_mul_of_nonneg_left hg hp).trans (one_stride B s (a s) j h2 hk)

noncomputable def growth (B n : ℕ) : ℚ :=
  ∏ g ∈ Finset.range n, ∏ t ∈ Finset.range B, gain B (g+1+t)

theorem growth_nonneg (B n : ℕ) : 0 ≤ growth B n := by
  apply Finset.prod_nonneg
  intro g _
  exact Finset.prod_nonneg (fun _ _ => zero_le_one.trans (gain_ge _ _))

theorem gen_growth (B n i : ℕ) (hi : B ≤ i) :
    growth B n * ((i : ℚ) - B) ≤ (generation n i : ℚ) - B := by
  induction n generalizing i with
  | zero =>
    simp [generation, growth]
  | succ n ih =>
    obtain ⟨j,hj,he,hg⟩ := expand_rounds B (generation n) (n+1) (i+1) i
      (gen_good n) (by omega) (rounds_upper n (i+1))
    have heq : (∏ t ∈ Finset.range (i+1), gain B (n+1+t)) =
        ∏ t ∈ Finset.range B, gain B (n+1+t) := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show B ≤ i+1 by omega)
      rw [hd, Finset.prod_range_add]
      have h1 : (∏ t ∈ Finset.range d, gain B (n+1+(B+t))) = 1 := by
        apply Finset.prod_eq_one
        intro t _
        have hb : n+1+(B+t)+1 ≤ finalTerm (n+1+(B+t)) := gen_bound _ _
        exact if_neg (by omega : ¬ finalTerm (n+1+(B+t)) ≤ B)
      rw [h1, mul_one]
    rw [heq] at hg
    simp only [generation, he, growth, Finset.prod_range_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hg (growth_nonneg B n)).trans (ih j (hi.trans hj))

theorem too_few (N : ℕ) (hN : 2*(N^3+1)+1 < finalTerm N) :
    ¬ (∀ n : ℕ, 0 < n → ∃ x y z : ℕ,
      Survives x ∧ Survives y ∧ Survives z ∧ x+y+z = 2*n+1) := by
  intro h
  let R := Finset.range N
  let f : ℕ × ℕ × ℕ → ℕ := fun p =>
    (finalTerm p.1 + finalTerm p.2.1 + finalTerm p.2.2 - 3)/2
  have sub : Finset.range (N^3+1) ⊆ (R ×ˢ R ×ˢ R).image f := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨x,y,z,hx,hy,hz,he⟩ := h (i+1) (by omega)
    obtain ⟨a,_,rfl⟩ := (survives_iff x).1 hx
    obtain ⟨b,_,rfl⟩ := (survives_iff y).1 hy
    obtain ⟨c,_,rfl⟩ := (survives_iff z).1 hz
    refine Finset.mem_image.mpr ⟨(a,b,c), ?_, ?_⟩
    · simp only [R, Finset.mem_product, Finset.mem_range]
      exact ⟨final_good.1.lt_iff_lt.mp (by omega), final_good.1.lt_iff_lt.mp (by omega),
        final_good.1.lt_iff_lt.mp (by omega)⟩
    · dsimp [f]
      omega
  have hc := (Finset.card_le_card sub).trans Finset.card_image_le
  simp only [R, Finset.card_range, Finset.card_product] at hc
  nlinarith

theorem growth_obstruction (B : ℕ) (hB : 4 ≤ B)
    (h : 16*(B : ℚ)^2+1 < growth B B) :
    ¬ (∀ n : ℕ, 0 < n → ∃ x y z : ℕ,
      Survives x ∧ Survives y ∧ Survives z ∧ x+y+z = 2*n+1) := by
  apply too_few (2*B)
  have h1 := gen_growth B B (2*B) (by omega)
  have h2 : (generation B (2*B) : ℚ) ≤ finalTerm (2*B) :=
    by exact_mod_cast gen_le_final B (2*B)
  have h3 : (4 : ℚ) ≤ B := by exact_mod_cast hB
  have h4 := mul_lt_mul_of_pos_right h (show (0 : ℚ) < B by linarith)
  have h5 : (2 : ℚ)*((2*B)^3+1)+1 < finalTerm (2*B) := by
    push_cast at h1
    linarith
  exact_mod_cast h5

theorem growth_diag (B : ℕ) :
    growth B B = ∏ j ∈ Finset.range B, gain B j ^ j := by
  have tail (j : ℕ) (h : B ≤ j) : gain B j = 1 := by
    have hh : j+1 ≤ finalTerm j := gen_bound j j
    exact if_neg (by omega : ¬ finalTerm j ≤ B)
  have row (g : ℕ) (hg : g ∈ Finset.range B) :
      (∏ t ∈ Finset.range B, gain B (g+1+t)) =
      ∏ j ∈ Finset.range B, if g < j then gain B j else 1 := by
    rw [Finset.mem_range] at hg
    let d := B-(g+1)
    have L : Finset.range B = Finset.range (d+(g+1)) := by
      congr 1
      omega
    have R : Finset.range B = Finset.range (g+1+d) := by
      congr 1
      omega
    conv_lhs => rw [L, Finset.prod_range_add]
    conv_rhs => rw [R, Finset.prod_range_add]
    rw [Finset.prod_eq_one (s := Finset.range (g+1))
        (f := fun i => gain B (g+1+(d+i))) (fun i _ => tail _ (by omega)),
        Finset.prod_eq_one (s := Finset.range (g+1))
        (f := fun j => if g < j then gain B j else 1)
        (fun i hi => if_neg (by rw [Finset.mem_range] at hi; omega)),
        mul_one, one_mul]
    exact Finset.prod_congr rfl (fun i _ => (if_pos (by omega : g < g+1+i)).symm)
  unfold growth
  rw [Finset.prod_congr rfl row, Finset.prod_comm]
  refine Finset.prod_congr rfl ?_
  intro j hj
  rw [Finset.mem_range] at hj
  have h : (Finset.range B).filter (fun g => g < j) = Finset.range j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.prod_filter, h, Finset.prod_const, Finset.card_range]

noncomputable def partialProduct (B n : ℕ) : ℚ :=
  ∏ j ∈ Finset.range n, gain B j ^ j

theorem bucket_bound {B x c d : ℕ} (hx : x ≤ B) (hd : c+d ≤ countFinal x) :
    partialProduct B c * (1 + 1/(x : ℚ)) ^ (∑ j ∈ Finset.range d, (c+j)) ≤
      partialProduct B (c+d) := by
  unfold partialProduct
  rw [Finset.prod_range_add, ← Finset.prod_pow_eq_pow_sum]
  apply mul_le_mul_of_nonneg_left
  · refine Finset.prod_le_prod (fun _ _ => by positivity) ?_
    intro j hj
    rw [Finset.mem_range] at hj
    have hn := (countFinal_spec x (c+j)).2 (by omega)
    have hp : 0 < finalTerm (c+j) :=
      lt_of_lt_of_le (Nat.succ_pos _) (gen_bound _ _)
    unfold gain
    rw [if_pos (hn.trans hx)]
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by exact_mod_cast hp)
      (by exact_mod_cast hn))
  · exact Finset.prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans (gain_ge _ _)) _


/-! Packed finite prefixes. The i-th digit occupies bits w*i through w*(i+1)-1. -/
def radix (w n : ℕ) := 1 <<< (w*n)
def digit (w v i : ℕ) := (v >>> (w*i)) % (2^w)
def catD (w n a b : ℕ) := a + (b <<< (w*n))

theorem rad_eq (w n : ℕ) : radix w n = (2^w)^n := by
  simp [radix, Nat.shiftLeft_eq, pow_mul]
theorem rad_pos (w n : ℕ) : 0 < radix w n := by rw [rad_eq]; positivity
theorem cat_eq (w n a b : ℕ) : catD w n a b = a + b * radix w n := by
  simp [radix, catD, Nat.shiftLeft_eq]
theorem rad_add (w n m : ℕ) : radix w (n+m) = radix w n * radix w m := by
  simp only [rad_eq, pow_add]
theorem digit_eq (w a i : ℕ) : digit w a i = a / radix w i % 2^w := by
  simp [digit, radix, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
theorem digit_mod (w a : ℕ) {i n : ℕ} (h : i < n) :
    digit w (a % radix w n) i = digit w a i := by
  have hd : radix w (i+1) ∣ radix w n := by
    rw [rad_eq, rad_eq]
    exact pow_dvd_pow _ h
  have aux (x : ℕ) : digit w x i = (x % radix w (i+1)) / radix w i := by
    rw [digit_eq, rad_eq, rad_eq, pow_succ, Nat.mod_mul_right_div_self]
  rw [aux, aux a, Nat.mod_mod_of_dvd _ hd]

theorem cat_low {w n a i : ℕ} (b : ℕ) (ha : a < radix w n) (hi : i < n) :
    digit w (catD w n a b) i = digit w a i := by
  rw [← digit_mod _ _ hi, cat_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

theorem cat_high {w n a : ℕ} (b i : ℕ) (ha : a < radix w n) :
    digit w (catD w n a b) (n+i) = digit w b i := by
  rw [digit_eq, digit_eq, cat_eq, rad_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_right _ _ (rad_pos _ _), Nat.div_eq_of_lt ha, zero_add]

theorem cat_bound {w n m a b : ℕ} (ha : a < radix w n) (hb : b < radix w m) :
    catD w n a b < radix w (n+m) := by
  rw [rad_add, cat_eq, mul_comm (radix w n)]
  exact (Nat.add_lt_add_right ha _).trans_le (by
    rw [add_comm, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hb)

theorem digit_tail (w v n i : ℕ) :
    digit w (v >>> (w*n)) i = digit w v (n+i) := by
  rw [digit_eq, digit_eq, rad_add, ← Nat.div_div_eq_div_mul]
  simp [radix, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]

def cut (k : ℕ) (b : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun _ v => v % radix 16 (k-1))
    (fun _ recu t v =>
      if t ≤ 1 then v % radix 16 (k-1)
      else
        let l := t/2
        catD 16 (l*(k-1)) (recu l (v % radix 16 (l*k)))
          (recu (t-l) (v >>> (16*(l*k))))) b

def del (v n k : ℕ) :=
  if n < k then v else
    let t := n/k
    catD 16 (t*(k-1)) (cut k 16 t (v % radix 16 (t*k))) (v >>> (16*(t*k)))

theorem offset (k l i : ℕ) (hk : 2 ≤ k) :
    l*(k-1)+i + (l*(k-1)+i)/(k-1) = l*k+(i+i/(k-1)) := by
  rw [show (l*(k-1)+i)/(k-1) = l+i/(k-1) by rw [mul_comm l, Nat.mul_add_div (by omega : 0 < k-1)], Nat.mul_sub, mul_one]
  have := Nat.mul_le_mul_left l (by omega : 1 ≤ k)
  omega

theorem cut_ok (k : ℕ) (hk : 2 ≤ k) (b t v : ℕ) (ht : 1 ≤ t) (hb : t ≤ 2^b) :
    cut k b t v < radix 16 (t*(k-1)) ∧
    ∀ i < t*(k-1), digit 16 (cut k b t v) i = digit 16 v (i+i/(k-1)) := by
  have unit (v u : ℕ) : cut k u 1 v = v % radix 16 (k-1) := by
    cases u <;> rfl
  induction b generalizing t v with
  | zero =>
    rw [show t = 1 by simpa using le_antisymm hb ht, unit, one_mul]
    exact ⟨Nat.mod_lt _ (rad_pos _ _), fun i hi => by
      rw [digit_mod _ _ hi, Nat.div_eq_of_lt hi, add_zero]⟩
  | succ b ih =>
    by_cases h : t ≤ 1
    · rw [le_antisymm h ht, unit, one_mul]
      exact ⟨Nat.mod_lt _ (rad_pos _ _), fun i hi => by
        rw [digit_mod _ _ hi, Nat.div_eq_of_lt hi, add_zero]⟩
    rw [pow_succ] at hb
    let l := t/2
    have hl : 1 ≤ l := by unfold l; omega
    have hr : 1 ≤ t-l := by unfold l; omega
    have L := ih l (v % radix 16 (l*k)) hl (by unfold l; omega)
    have R := ih (t-l) (v >>> (16*(l*k))) hr (by unfold l; omega)
    have ht' : t*(k-1) = l*(k-1)+(t-l)*(k-1) := by
      rw [← add_mul, Nat.add_sub_of_le (by unfold l; omega)]
    have he : cut k (b+1) t v = catD 16 (l*(k-1))
        (cut k b l (v % radix 16 (l*k))) (cut k b (t-l) (v >>> (16*(l*k)))) :=
      if_neg h
    rw [he, ht']
    refine ⟨cat_bound L.1 R.1, fun i hi => ?_⟩
    rcases lt_or_ge i (l*(k-1)) with H|H
    · rw [cat_low _ L.1 H, L.2 _ H, digit_mod]
      have hh := (Nat.div_lt_iff_lt_mul (show 0 < k-1 by omega)).2 H
      rw [Nat.mul_sub, mul_one] at H
      omega
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le H
      rw [cat_high _ _ L.1, R.2 _ (by omega), digit_tail, offset k l j hk]

theorem del_ok {k n v : ℕ} (hk : 2 ≤ k) (hn : n < 65536) (i : ℕ) (hi : i < shrink k n) :
    digit 16 (del v n k) i = digit 16 v (i+i/(k-1)) := by
  unfold del
  split
  next h =>
    have hin : i < n := hi.trans_le (Nat.sub_le _ _)
    have : i < k-1 := by omega
    rw [Nat.div_eq_of_lt this, add_zero]
  next h =>
    let t := n/k
    have hc := cut_ok k hk 16 t (v % radix 16 (t*k))
      (Nat.div_pos (by omega) (by omega)) ((Nat.div_le_self _ _).trans (by norm_num; omega))
    rcases lt_or_ge i (t*(k-1)) with H|H
    · rw [cat_low _ hc.1 H, hc.2 _ H, digit_mod]
      have hh := (Nat.div_lt_iff_lt_mul (show 0 < k-1 by omega)).2 H
      rw [Nat.mul_sub, mul_one] at H
      omega
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le H
      rw [cat_high _ _ hc.1, digit_tail, offset _ _ _ hk]
      have ht : n = t*k+n%k := (Nat.div_add_mod' n k).symm
      have he : n/k = t := rfl
      have hu := Nat.mod_lt n (by omega : 0 < k)
      unfold shrink at hi
      rw [Nat.mul_sub, mul_one] at hi
      rw [Nat.div_eq_of_lt (by omega : j < k-1), add_zero]

def Dbase : ℕ := 2^56
def Cbase : ℕ := 2^80
def Rbase : ℕ := 2^144
def recip (k : ℕ) := (Cbase+k-1)/k
def mask (len : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
  (fun _ a => (Dbase-1) + (a <<< 144)) len
def vec (k m v : ℕ) := v - (((v*recip k) >>> 80) &&& m)

theorem recip_correct {k n : ℕ} (hk : 2 ≤ k) (hk' : k < 65536) (hn : n < Dbase) :
    n * recip k / Cbase = n/k ∧ n * recip k < Rbase := by
  have hp : 0 < k := by omega
  have hu := Nat.div_mul_le_self (Cbase+k-1) k
  change recip k * k ≤ _ at hu
  have hd := Nat.mod_add_div' (Cbase+k-1) k
  have hm := Nat.mod_lt (Cbase+k-1) hp
  have hl : Cbase ≤ recip k * k := by unfold recip; omega
  have hC : 0 < Cbase := by decide
  have hx : n*k < Cbase := (Nat.mul_le_mul hn.le hk'.le).trans_lt (by decide)
  constructor
  · apply le_antisymm
    · apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hC).2
      apply Nat.lt_of_mul_lt_mul_right (a := k)
      have H := Nat.mul_le_mul_left n (show recip k * k ≤ Cbase+k by omega)
      have H' := Nat.mul_le_mul_right Cbase (show n+1 ≤ (n/k+1)*k by
        rw [add_mul,one_mul]
        have := Nat.mod_lt n hp
        have := Nat.mod_add_div' n k
        omega)
      nlinarith
    · apply (Nat.le_div_iff_mul_le hC).2
      apply Nat.le_of_mul_le_mul_right _ hp
      have H := Nat.mul_le_mul_left n hl
      have H' := Nat.mul_le_mul_right Cbase (Nat.div_mul_le_self n k)
      nlinarith
  · have hr : recip k ≤ Cbase+65536 :=
      (Nat.div_le_self _ _).trans (by omega)
    exact (Nat.mul_le_mul hn.le hr).trans_lt (by decide)

def Fits (n v : ℕ) : Prop := ∀ i < n, digit 144 v i < Dbase

theorem vec_ok {k : ℕ} (hk : 2 ≤ k) (hk' : k < 65536)
    (n v : ℕ) (h : Fits n v) (i : ℕ) (hi : i < n) :
    digit 144 (vec k (mask n) v) i = shrink k (digit 144 v i) := by
  induction n generalizing i v with
  | zero => omega
  | succ n ih =>
    let a := v % Rbase
    let b := v / Rbase
    have ha : a < Dbase := by simpa [a,Rbase,digit] using h 0 (by omega)
    have hv : v = a + b * Rbase := (Nat.mod_add_div' _ _).symm
    have hb (j : ℕ) : digit 144 b j = digit 144 v (j+1) := by
      rw [add_comm j, ← digit_tail]
      simp [b, Rbase, Nat.shiftRight_eq_div_pow]
    have hr := recip_correct hk hk' ha
    let q := fun v m : ℕ => ((v * recip k) >>> 80) &&& m
    have hm : mask (n+1) = Dbase-1 + mask n * Rbase := by
      change (Dbase-1) + (mask n <<< 144) = _
      rw [Nat.shiftLeft_eq]; rfl
    have h1 : v*recip k = a*recip k + b*recip k * Rbase := by
      conv_lhs => rw [hv]
      ring
    have h2 : q v (mask (n+1)) % Rbase = a/k := by
      unfold q Rbase
      rw [Nat.and_mod_two_pow, hm]
      change _ &&& ((Dbase-1 + mask n * Rbase) % Rbase) = _
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by decide : Dbase-1 < Rbase)]
      rw [show Dbase = 2^56 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 56 ≤ 144)), Nat.shiftRight_eq_div_pow, h1]
      have hc : Rbase = 2^56*2^80*256 := by decide
      rw [hc, show a * recip k + b * recip k * (2^56*2^80*256) =
            a * recip k + (b * recip k * 256 * 2^56) * 2^80 by ring,
          Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right,
          show 2^80 = Cbase from rfl, hr.1]
      exact Nat.mod_eq_of_lt ((Nat.div_le_self a k).trans_lt ha)
    have h3 : q v (mask (n+1)) / Rbase = q b (mask n) := by
      unfold q Rbase
      rw [Nat.and_div_two_pow, hm]
      change _ &&& ((Dbase-1 + mask n * Rbase) / Rbase) = _
      rw [Nat.add_mul_div_right _ _ (by decide : 0 < Rbase),
        Nat.div_eq_of_lt (by decide : Dbase-1 < Rbase), zero_add,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        mul_comm (2^80), ← Nat.div_div_eq_div_mul, h1, show 2^144 = Rbase from rfl,
        Nat.add_mul_div_right _ _ (by decide : 0 < Rbase), Nat.div_eq_of_lt hr.2, zero_add]
    have h4 := Nat.mod_add_div' (q v (mask (n+1))) Rbase
    rw [h2,h3] at h4
    have h5 : q b (mask n) ≤ b := by
      have hh : recip k ≤ Cbase := by
        apply (Nat.div_le_iff_le_mul (by omega : 0 < k)).2
        have : Cbase * 2 ≤ Cbase * k := Nat.mul_le_mul_left _ hk
        omega
      refine Nat.and_le_left.trans ?_
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hh)
    have he : vec k (mask (n+1)) v =
        catD 144 1 (shrink k a) (vec k (mask n) b) := by
      rw [cat_eq, rad_eq, pow_one]
      change v - q v (mask (n+1)) = a - a/k + (b - q b (mask n)) * Rbase
      rw [← h4, Nat.sub_mul]
      have := Nat.mul_le_mul_right Rbase h5
      have := Nat.div_le_self a k
      omega
    have ht : shrink k a < radix 144 1 := by
      have : Dbase ≤ radix 144 1 := by decide
      unfold shrink; omega
    rw [he]
    cases i with
    | zero =>
      rw [cat_low _ ht (by decide)]
      have hs : shrink k a < Rbase := by exact ht
      simp only [digit, mul_zero, Nat.shiftRight_zero]
      exact Nat.mod_eq_of_lt hs
    | succ i =>
      rw [add_comm i, cat_high _ _ ht, ih b (fun j hj => by rw [hb]; exact h _ (by omega))
        i (by omega), hb, add_comm i]

def first (n : ℕ) := (n * radix 16 n * 65535 + 1 - radix 16 n) / (65535*65535)

theorem first_ok (n : ℕ) (hn : n < 65536) :
    first n < radix 16 n ∧
    first n * (65535*65535) + radix 16 n = n * radix 16 n * 65535 + 1 ∧
    ∀ i < n, digit 16 (first n) i = i+1 := by
  induction n with
  | zero => exact ⟨by decide, by decide, by omega⟩
  | succ n ih =>
    obtain ⟨hl,he,hd⟩ := ih (by omega)
    let y := catD 16 n (first n) (n+1)
    have hr : radix 16 1 = 65536 := by decide
    have hi : n+1 < radix 16 1 := by omega
    have h : y * (65535*65535) + radix 16 (n+1) =
        (n+1) * radix 16 (n+1) * 65535 + 1 := by
      unfold y
      rw [cat_eq, rad_add, hr]
      nlinarith only [he]
    have hy : first (n+1) = y := by
      unfold first
      rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide)]
    rw [hy]
    refine ⟨cat_bound hl hi, h, fun i hi' => ?_⟩
    rcases lt_or_eq_of_le (by omega : i ≤ n) with lt|rfl
    · exact (cat_low _ hl lt).trans (hd _ lt)
    · change digit 16 (catD 16 i (first i) (i+1)) (i+0) = _
      rw [cat_high _ _ hl]
      simpa [digit] using Nat.mod_eq_of_lt (show i+1 < 2^16 from hn)

/-! A complete pass is the pointwise eventual value of its finite prefixes. -/
def Pass (a : ℕ → ℕ) (s : ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ i, ∃ r, ∀ t ≥ r, sieveRounds a s t i = b i

theorem pass_gen (g : ℕ) : Pass (generation g) (g+1) (generation (g+1)) := by
  intro i
  refine ⟨i+1, fun t ht => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
  exact extend_rounds _ (gen_bound g) _ _ _ _ (by omega)

variable {a b : ℕ → ℕ} {s : ℕ}

theorem Pass.step (h : Pass a s b) : Pass (deleteEvery a (a s)) (s+1) b := by
  intro i
  obtain ⟨r,hr⟩ := h i
  exact ⟨r, fun t ht => hr (t+1) (by omega)⟩

theorem Pass.entry (h : Pass a s b) (ha : Good a) (hk : s+1 < a s) :
    a s = b s := by
  obtain ⟨r,hr⟩ := h s
  exact (rounds_prefix ha s r s hk).symm.trans (hr r le_rfl)

theorem Good.lb (ha : Good a) (i : ℕ) : i+1 ≤ a i := by
  have hm : ∀ j, j+1 ≤ a j := by
    intro j
    induction j with
    | zero => rw [ha.2.1]
    | succ j ih => exact lt_of_le_of_lt ih (ha.1 (Nat.lt_succ_self j))
  exact hm i

theorem Good.exists (ha : Good a) (x : ℕ) : ∃ i, x < a i :=
  ⟨x,ha.lb x⟩

noncomputable def cnt (a : ℕ → ℕ) (x : ℕ) : ℕ := by
  classical
  exact if h : Good a then Nat.find (h.exists x) else 0

theorem count_spec (ha : Good a) (x i : ℕ) : a i ≤ x ↔ i < cnt a x := by
  classical
  unfold cnt
  rw [dif_pos ha]
  constructor
  · intro h
    exact ha.1.lt_iff_lt.mp (h.trans_lt (Nat.find_spec (ha.exists x)))
  · intro h
    exact le_of_not_gt (Nat.find_min (ha.exists x) h)

theorem cnt_ext {u v : ℕ} (h : ∀ i, i < u ↔ i < v) : u = v := by
  have := h u
  have := h v
  omega

theorem count_gen (g x : ℕ) : cnt (generation g) x = rankGen g x := by
  apply cnt_ext
  intro i
  rw [← count_spec (gen_good g), rankGen_spec]

theorem count_drop (ha : Good a) {k : ℕ} (hk : 2 ≤ k) (x : ℕ) :
    cnt (deleteEvery a k) x = shrink k (cnt a x) := by
  apply cnt_ext
  intro i
  rw [← count_spec (delete_good ha k)]
  unfold deleteEvery
  rw [count_spec ha, shrink_spec hk]

theorem pass_le (h : Pass a s b) (ha : Good a) (hb : Good b) (x : ℕ) :
    cnt b x ≤ cnt a x := by
  by_contra! hh
  obtain ⟨r,hr⟩ := h (cnt a x)
  obtain ⟨j,hj,he⟩ := rounds_le a s r (cnt a x)
  have hl := (count_spec hb x _).2 hh
  rw [← hr r le_rfl, he] at hl
  exact (count_spec ha x j).mp hl |>.not_ge hj

theorem pass_fixed (h : Pass a s b) (ha : Good a) (hb : Good b)
    (x : ℕ) (hc : cnt a x < a s) : cnt b x = cnt a x := by
  refine le_antisymm (pass_le h ha hb x) ?_
  by_contra! hh
  obtain ⟨r,hr⟩ := h (cnt b x)
  have he := (rounds_prefix ha s r (cnt b x) (by omega)).symm.trans (hr r le_rfl)
  have hl := (count_spec ha x _).2 hh
  rw [he] at hl
  exact (lt_irrefl _) ((count_spec hb x _).1 hl)

theorem shrink_mono (k : ℕ) (hk : 2 ≤ k) : Monotone (shrink k) := by
  intro m n h
  by_contra! hh
  have := (shrink_spec hk m _).2 hh
  exact (lt_irrefl _) ((shrink_spec hk n _).1 (this.trans_le h))

theorem cnt_mono_gen {g h : ℕ} (hg : g ≤ h) (x : ℕ) :
    cnt (generation h) x ≤ cnt (generation g) x := by
  induction h, hg using Nat.le_induction with
  | base => exact le_rfl
  | succ h _ ih => exact (pass_le (pass_gen h) (gen_good _) (gen_good _) _).trans ih


/-! A geometric grid, exact small strides, and outward rounding via O(1) Okasaki-queue sweeps. -/
def K : ℕ := 55000
def W : ℕ := 580
def X (i : ℕ) := Nat.rec (motive := fun _ => ℕ) K (fun _ x => x+(x+23)/24) i
def Q : ℕ := 2^64
def lo (u i : ℕ) := digit 144 u (2*i)
def hi (u i : ℕ) := digit 144 u (2*i+1)

def maskW : ℕ := ((1 <<< (144 * (2 * W))) - 1) / ((1 <<< 144) - 1) * (Dbase - 1)

set_option maxRecDepth 10000 in
theorem maskW_eq : maskW = mask (2*W) := by decide +kernel

structure Data where
  n : ℕ
  v : ℕ
  u : ℕ

def front (fuel : ℕ) : ℕ → Data → Data :=
  Nat.rec (motive := fun _ => ℕ → Data → Data) (fun _ a => a)
    (fun _ recu s a =>
      if Nat.blt s a.n then
        let k := digit 16 a.v s
        recu (Nat.add s 1) ⟨shrink k a.n, del a.v a.n k, vec k maskW a.u⟩
      else a) fuel

def roundUp (m d : ℕ) := (m+d-1)/d
def bot (n x d : ℕ) := roundUp (min n x * d) Q
def top (m e f : ℕ) := min m (m*e/Q+f)
def updD (d y q : ℕ) := d*(y-q)/y
def updE (e x p : ℕ) := roundUp (e*x) (x+p)

inductive LNode where
  | nil
  | cons (x d : ℕ) (tl : LNode)

inductive RNode where
  | nil
  | cons (x e f : ℕ) (tl : RNode)

inductive UNode where
  | nil
  | cons (a b : ℕ) (tl : UNode)
  deriving DecidableEq

def LNode.revAux : LNode → LNode → LNode
  | .nil, acc => acc
  | .cons x d tl, acc => revAux tl (.cons x d acc)

def RNode.revAux : RNode → RNode → RNode
  | .nil, acc => acc
  | .cons x e f tl, acc => revAux tl (.cons x e f acc)

def UNode.revAux : UNode → UNode → UNode
  | .nil, acc => acc
  | .cons a b tl, acc => revAux tl (.cons a b acc)

def UNode.len : UNode → ℕ
  | .nil => 0
  | .cons _ _ tl => tl.len + 1

def UNode.hiAt : UNode → ℕ → ℕ
  | .nil, _ => 0
  | .cons _ b _, 0 => b
  | .cons _ _ tl, i + 1 => tl.hiAt i

def UNode.beq : UNode → UNode → Bool
  | .nil, .nil => true
  | .cons a1 b1 t1, .cons a2 b2 t2 =>
    if Nat.beq a1 a2 then if Nat.beq b1 b2 then UNode.beq t1 t2 else false else false
  | _, _ => false

theorem UNode.beq_eq_true {u v : UNode} (h : UNode.beq u v = true) : u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons => simp [UNode.beq] at h
  | cons a1 b1 t1 ih =>
    cases v with
    | nil => simp [UNode.beq] at h
    | cons a2 b2 t2 =>
      simp only [UNode.beq] at h
      split at h; swap; · contradiction
      split at h; swap; · contradiction
      rename_i ha hb
      rw [Nat.eq_of_beq_eq_true ha, Nat.eq_of_beq_eq_true hb, ih h]

def nmin (a b : ℕ) : ℕ := if Nat.ble a b then a else b
def nmax (a b : ℕ) : ℕ := if Nat.ble a b then b else a

theorem nmin_eq (a b : ℕ) : nmin a b = min a b := by
  unfold nmin
  split
  next h => exact (min_eq_left (Nat.le_of_ble_eq_true h)).symm
  next h =>
    have hlt : b < a := Nat.lt_of_not_le (fun hle => h (Nat.ble_eq.mpr hle))
    exact (min_eq_right hlt.le).symm

theorem nmax_eq (a b : ℕ) : nmax a b = max a b := by
  unfold nmax
  split
  next h => exact (max_eq_right (Nat.le_of_ble_eq_true h)).symm
  next h =>
    have hlt : b < a := Nat.lt_of_not_le (fun hle => h (Nat.ble_eq.mpr hle))
    exact (max_eq_left hlt.le).symm

def Qlit : ℕ := 18446744073709551616
theorem Qlit_eq : Qlit = Q := by decide

def botF (n x d : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add (Nat.mul (nmin n x) d) Qlit) 1) Qlit
def topF (m e f : ℕ) : ℕ := nmin m (Nat.add (Nat.div (Nat.mul m e) Qlit) f)
def updDF (d y q : ℕ) : ℕ := Nat.div (Nat.mul d (Nat.sub y q)) y
def updEF (e x p : ℕ) : ℕ :=
  let den := Nat.add x p
  Nat.div (Nat.sub (Nat.add (Nat.mul e x) den) 1) den

theorem botF_eq (n x d : ℕ) : botF n x d = bot n x d := by
  simp only [botF, bot, roundUp, nmin_eq, Qlit_eq]; rfl

theorem topF_eq (m e f : ℕ) : topF m e f = top m e f := by
  simp only [topF, top, nmin_eq, Qlit_eq]; rfl

theorem updDF_eq (d y q : ℕ) : updDF d y q = updD d y q := rfl
theorem updEF_eq (e x p : ℕ) : updEF e x p = updE e x p := rfl

def buildX : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | n+1, x => x :: buildX n (Nat.add x (Nat.div (Nat.add x 23) 24))

def Xs : List ℕ := buildX W K

def dropL (n : ℕ) : ℕ → ℕ → ℕ → LNode → LNode → (ℕ → ℕ → LNode → LNode → UNode) → UNode
  | 0, hx, hd, lf, lb, k => k hx hd lf lb
  | _ + 1, hx, hd, .nil, .nil, k => k hx hd .nil .nil
  | fuel + 1, hx, hd, .nil, lb, k =>
    if Nat.blt hx n then
      match lb.revAux .nil with
      | .nil => k hx hd .nil .nil
      | .cons x2 d2 tl => dropL n fuel x2 d2 tl .nil k
    else k hx hd .nil lb
  | fuel + 1, hx, hd, .cons x2 d2 tl, lb, k =>
    if Nat.blt hx n then dropL n fuel x2 d2 tl lb k
    else k hx hd (.cons x2 d2 tl) lb

def dropR (m : ℕ) : ℕ → ℕ → ℕ → ℕ → RNode → RNode → (ℕ → ℕ → ℕ → RNode → RNode → UNode) → UNode
  | 0, hx, he, hf, rf, rb, k => k hx he hf rf rb
  | _ + 1, hx, he, hf, .nil, .nil, k => k hx he hf .nil .nil
  | fuel + 1, hx, he, hf, .nil, rb, k =>
    match rb.revAux .nil with
    | .nil => k hx he hf .nil .nil
    | .cons x2 e2 f2 tl =>
      if Nat.blt x2 m then dropR m fuel x2 e2 f2 tl .nil k
      else k hx he hf (.cons x2 e2 f2 tl) .nil
  | fuel + 1, hx, he, hf, .cons x2 e2 f2 tl, rb, k =>
    if Nat.blt x2 m then dropR m fuel x2 e2 f2 tl rb k
    else k hx he hf (.cons x2 e2 f2 tl) rb

def sweepLoop (s w sw1 : ℕ) (wIsOne : Bool) :
    UNode → List ℕ →
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    ℕ → ℕ → LNode → LNode →
    ℕ → ℕ → ℕ → RNode → RNode →
    UNode → UNode
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, acc => acc.revAux .nil
  | .cons n m us, xi :: xi1 :: xs, ta, tb, q, p, di, ei, lhx, lhd, lf, lb, rhx, rhe, rhf, rf, rb, acc =>
    dropL n W lhx lhd lf lb fun xl dl lf1 lb1 =>
    dropR m W rhx rhe rhf rf rb fun xr er fr rf1 rb1 =>
      let a := nmax ta (botF n xl dl)
      let b := nmax tb (topF m er fr)
      let q' := nmax q (Nat.sub (if wIsOne then b else m) s)
      let p' := nmax p (Nat.sub a sw1)
      let d' := updDF di xi (Nat.mul w (Nat.sub q' q))
      let e' := updEF ei xi1 (Nat.mul w (Nat.sub p' p))
      let f' := Nat.mul w p'
      sweepLoop s w sw1 wIsOne us (xi1 :: xs) a b q' p' d' e'
        xl dl lf1 (.cons xi1 d' lb1)
        xr er fr rf1 (.cons xi1 e' f' rb1)
        (.cons a b acc)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, acc => acc.revAux .nil

def sweepFast (s w n : ℕ) (u : UNode) : UNode :=
  sweepLoop s w (Nat.sub (Nat.add s w) 1) (Nat.beq w 1) u Xs n n 0 0 Qlit Qlit
    K Qlit .nil .nil K Qlit 0 .nil .nil .nil

def packTree : ℕ → ℕ → UNode → ℕ × UNode
  | 0, _, .cons a b tl => (Nat.add a (Nat.shiftLeft b 144), tl)
  | 0, _, .nil => (0, .nil)
  | b + 1, n, u =>
    if Nat.ble n 1 then
      match u with
      | .cons a b' tl => (Nat.add a (Nat.shiftLeft b' 144), tl)
      | .nil => (0, .nil)
    else
      let l := Nat.div n 2
      match packTree b l u with
      | (v1, u1) =>
        match packTree b (Nat.sub n l) u1 with
        | (v2, u2) => (Nat.add v1 (Nat.shiftLeft v2 (Nat.mul 288 l)), u2)

def unpackTree : ℕ → ℕ → ℕ → UNode → UNode
  | 0, _, v, acc => .cons (Nat.mod v Rbase) (Nat.mod (Nat.shiftRight v 144) Rbase) acc
  | b + 1, n, v, acc =>
    if Nat.ble n 1 then
      .cons (Nat.mod v Rbase) (Nat.mod (Nat.shiftRight v 144) Rbase) acc
    else
      let l := Nat.div n 2
      let acc2 := unpackTree b (Nat.sub n l) (Nat.shiftRight v (Nat.mul 288 l)) acc
      unpackTree b l (Nat.mod v (Nat.shiftLeft 1 (Nat.mul 288 l))) acc2

def unpackHex : ℕ → ℕ → ℕ → UNode → UNode
  | 0, _, v, acc => .cons (Nat.mod v (2^48)) (Nat.mod (Nat.shiftRight v 48) (2^48)) acc
  | b + 1, n, v, acc =>
    if Nat.ble n 1 then
      .cons (Nat.mod v (2^48)) (Nat.mod (Nat.shiftRight v 48) (2^48)) acc
    else
      let l := Nat.div n 2
      let acc2 := unpackHex b (Nat.sub n l) (Nat.shiftRight v (Nat.mul 96 l)) acc
      unpackHex b l (Nat.mod v (Nat.shiftLeft 1 (Nat.mul 96 l))) acc2

def buildInitU : List ℕ → UNode
  | [] => .nil
  | x :: xs => .cons x x (buildInitU xs)

structure FastData where
  n : ℕ
  v : ℕ
  u : UNode

structure State where
  g : ℕ
  dat : FastData

def init : State := ⟨0, K, first K, buildInitU Xs.tail⟩
def width (g n : ℕ) := if Nat.blt (Nat.add g 1) n then 1 else nmin 65536 (nmax 1 (Nat.add (Nat.div g 20) 1))

def doBlock (fuel : ℕ) (c : State) : State :=
  let w := width c.g c.dat.n
  if Nat.blt (Nat.add c.g 1) c.dat.n then
    let u0 := (packTree 10 W c.dat.u).1
    let x := front fuel (Nat.add c.g 1) ⟨c.dat.n, c.dat.v, u0⟩
    let u1 := unpackTree 10 W x.u .nil
    let s := nmax (Nat.add c.g 1) x.n
    ⟨Nat.add c.g w, x.n, x.v, sweepFast s w x.n u1⟩
  else
    let s := nmax (Nat.add c.g 1) c.dat.n
    ⟨Nat.add c.g w, c.dat.n, c.dat.v, sweepFast s w c.dat.n c.dat.u⟩

def block (c : State) := doBlock K c

def it (c : State) (b : ℕ) := Nat.rec (motive := fun _ => State) c (fun _ y => block y) b

/-! A tail begins where the stride values already agree with the output. -/
def Tail (a : ℕ → ℕ) (s : ℕ) (b : ℕ → ℕ) :=
  Good a ∧ Pass a s b ∧ s+1 < a s

theorem Tail.step (h : Tail a s b) : Tail (deleteEvery a (a s)) (s+1) b := by
  refine ⟨delete_good h.1 _,h.2.1.step,lt_of_le_of_lt h.2.2 ?_⟩
  exact h.1.1 (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))

noncomputable def fac (x : ℕ) : ℚ := 1 - 1/(x:ℚ)
noncomputable def coeff (b : ℕ → ℕ) (s q : ℕ) :=
  ∏ j ∈ Finset.range q, fac (b (s+j))

theorem fac_box (x : ℕ) (hx : 0 < x) : 0 ≤ fac x ∧ fac x ≤ 1 := by
  have h : (1:ℚ) ≤ x := by exact_mod_cast (show 1 ≤ x from hx)
  unfold fac
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℚ) < x)).2 (by linarith)),
    sub_le_self _ (by positivity)⟩

theorem fac_mono {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : fac x ≤ fac y :=
  sub_le_sub_left (one_div_le_one_div_of_le (by exact_mod_cast hx) (by exact_mod_cast h)) _

theorem coeff_box (hb : Good b) (s q : ℕ) : 0 ≤ coeff b s q ∧ coeff b s q ≤ 1 := by
  unfold coeff
  have h (i : ℕ) := fac_box (b i) ((Nat.succ_pos _).trans_le (hb.lb i))
  exact ⟨Finset.prod_nonneg (fun j _ => (h _).1),
    Finset.prod_le_one (fun j _ => (h _).1) (fun j _ => (h _).2)⟩

theorem coeff_cons (b : ℕ → ℕ) (s q : ℕ) :
    coeff b s (q+1) = fac (b s) * coeff b (s+1) q := by
  unfold coeff
  rw [Finset.prod_range_succ', add_zero, mul_comm]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => by rw [show s+(i+1)=s+1+i by omega])

theorem shrink_box (k n : ℕ) (hk : 2 ≤ k) :
    (n:ℚ)*fac k ≤ shrink k n ∧ (shrink k n : ℚ) ≤ (n:ℚ)*fac k + 1 := by
  have hp : (0:ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hl : (↑(n/k:ℕ):ℚ) ≤ n/(k:ℚ) :=
    (le_div_iff₀ hp).2 (by exact_mod_cast Nat.div_mul_le_self n k)
  have hu : (n:ℚ)/k < ↑(n/k:ℕ)+1 :=
    (div_lt_iff₀ hp).2 (by
      exact_mod_cast (show n < (n/k+1)*k by
        rw [add_mul,one_mul]
        have := Nat.mod_lt n (show 0 < k by omega)
        have := Nat.mod_add_div' n k
        omega))
  unfold fac shrink
  rw [Nat.cast_sub (Nat.div_le_self _ _), mul_sub, mul_one, ← mul_div_assoc, mul_one]
  constructor <;> linarith

theorem tail_upper (h : Tail a s b) (hb : Good b) (q z : ℕ) :
    (cnt b z : ℚ) ≤ (cnt a z : ℚ)*coeff b s q + q := by
  induction q generalizing a s with
  | zero =>
    simpa [coeff] using (show (cnt b z : ℚ) ≤ cnt a z by
      exact_mod_cast pass_le h.2.1 h.1 hb z)
  | succ q ih =>
    have hk : 2 ≤ a s := by have := h.2.2; omega
    have hu := ih h.step
    rw [count_drop h.1 hk] at hu
    rw [coeff_cons, ← h.2.1.entry h.1 h.2.2, Nat.cast_succ]
    obtain ⟨hl,hr⟩ := coeff_box hb (s+1) q
    have he := mul_le_mul_of_nonneg_right (shrink_box _ (cnt a z) hk).2 hl
    linarith

theorem tail_lower (h : Tail a s b) (hb : Good b) (q x z n : ℕ)
    (hx : cnt b x ≤ s+q) (hn : n ≤ cnt a z) (hn' : n ≤ x) :
    (n:ℚ)*coeff b s q ≤ cnt b z := by
  induction q generalizing a s n with
  | zero =>
    simp only [coeff, Finset.range_zero, Finset.prod_empty, mul_one]
    suffices n ≤ cnt b z by exact_mod_cast this
    have hk : x < a s := by
      rw [h.2.1.entry h.1 h.2.2]
      exact lt_of_not_ge (fun he => by have := (count_spec hb _ _).1 he; omega)
    by_contra! hh
    obtain ⟨r,hr⟩ := h.2.1 (cnt b z)
    have he := (rounds_prefix h.1 s r (cnt b z) (by omega)).symm.trans (hr r le_rfl)
    have hl := (count_spec h.1 z _).2 (hh.trans_le hn)
    rw [he] at hl
    exact (lt_irrefl _) ((count_spec hb z _).1 hl)
  | succ q ih =>
    have hk : 2 ≤ a s := by have := h.2.2; omega
    rw [coeff_cons, ← h.2.1.entry h.1 h.2.2, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (shrink_box _ n hk).1 (coeff_box hb _ _).1).trans
      (ih h.step _ (by omega) ?_ ((Nat.sub_le _ _).trans hn'))
    rw [count_drop h.1 hk]
    exact shrink_mono _ hk hn

variable {c : ℕ → ℕ → ℕ} {w : ℕ}

structure Batch (c : ℕ → ℕ → ℕ) (s w : ℕ) : Prop where
  good : ∀ j, Good (c j)
  pos : 1 ≤ w
  small : w ≤ 65536
  tails : ∀ j < w, Tail (c j) (s+j) (c (j+1))

noncomputable def vol (c : ℕ → ℕ → ℕ) (s w q : ℕ) :=
  ∏ j ∈ Finset.range w, coeff (c (j+1)) (s+j) q

theorem Batch.mono (H : Batch c s w) {j k : ℕ} (h : j ≤ k) (hk : k ≤ w) (x : ℕ) :
    cnt (c k) x ≤ cnt (c j) x := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (pass_le (H.tails k hk).2.1 (H.good _) (H.good _) _).trans (ih (by omega))

theorem Batch.box (H : Batch c s w) (k q : ℕ) :
    0 ≤ vol c s k q ∧ vol c s k q ≤ 1 := by
  unfold vol
  exact ⟨Finset.prod_nonneg (fun _ _ => (coeff_box (H.good _) _ _).1),
    Finset.prod_le_one (fun _ _ => (coeff_box (H.good _) _ _).1)
      (fun _ _ => (coeff_box (H.good _) _ _).2)⟩

theorem Batch.upper (H : Batch c s w) (p z m : ℕ) (hm : cnt (c 0) z ≤ m)
    (k : ℕ) (hk : k ≤ w) :
    (cnt (c k) z : ℚ) ≤ (m : ℚ)*vol c s k p + ↑(k*p : ℕ) := by
  induction k with
  | zero => simpa [vol] using (show (cnt (c 0) z : ℚ) ≤ m by exact_mod_cast hm)
  | succ k ih =>
    have he := tail_upper (H.tails k hk) (H.good _) p z
    have h := coeff_box (H.good (k+1)) (s+k) p
    have h1 := mul_le_mul_of_nonneg_right (ih (by omega)) h.1
    have h2 := mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ (↑(k*p:ℕ) : ℚ))
    rw [vol, Finset.prod_range_succ, ← show vol c s k p = ∏ j ∈ Finset.range k, coeff (c (j+1)) (s+j) p from rfl, Nat.succ_mul, Nat.cast_add]
    linarith

theorem Batch.lower (H : Batch c s w) (q x z n : ℕ)
    (hx : ∀ j < w, cnt (c (j+1)) x ≤ s+j+q) (hn : n ≤ cnt (c 0) z) (hn' : n ≤ x)
    (k : ℕ) (hk : k ≤ w) :
    (n:ℚ)*vol c s k q ≤ cnt (c k) z := by
  induction k with
  | zero => simpa [vol] using (show (n:ℚ) ≤ cnt (c 0) z by exact_mod_cast hn)
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := mul_le_mul_of_nonneg_left (H.box k q).2 (by positivity : 0 ≤ (n : ℚ))
    have h3 : (n:ℚ)*vol c s k q ≤ (min (cnt (c k) z) x : ℕ) := by
      rw [Nat.cast_min]
      exact le_min h1 (by simpa using h2.trans (by rw [mul_one]; exact_mod_cast hn'))
    have he := tail_lower (H.tails k hk) (H.good _) q x z _ (hx k hk)
      (min_le_left _ _) (min_le_right _ _)
    rw [vol, Finset.prod_range_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h3 (coeff_box (H.good _) _ _).1).trans he

theorem vol_add (c : ℕ → ℕ → ℕ) (s w q d : ℕ) :
    vol c s w (q+d) = vol c s w q *
    ∏ j ∈ Finset.range w, ∏ i ∈ Finset.range d, fac (c (j+1) (s+j+(q+i))) := by
  simp only [vol, coeff, Finset.prod_range_add, Finset.prod_mul_distrib]

theorem vol_low (H : Batch c s w) {q y : ℕ}
    (hy : ∀ j < w, cnt (c (j+1)) y ≤ s+j+q) (hy' : 0 < y) (d : ℕ) :
    vol c s w q * fac y ^ (w*d) ≤ vol c s w (q+d) := by
  rw [vol_add, mul_comm w, pow_mul, ← Finset.card_range w, ← Finset.prod_const, Finset.card_range]
  apply mul_le_mul_of_nonneg_left _ (H.box _ _).1
  refine Finset.prod_le_prod (fun _ _ => pow_nonneg (fac_box _ hy').1 _) ?_
  intro j hj
  rw [Finset.mem_range] at hj
  rw [← Finset.card_range d, ← Finset.prod_const, Finset.card_range]
  refine Finset.prod_le_prod (fun _ _ => (fac_box _ hy').1) ?_
  intro i hi
  apply fac_mono hy'
  have hh := hy j hj
  by_contra! lt
  have := (count_spec (H.good (j+1)) y _).1 lt.le
  omega

theorem vol_high (H : Batch c s w) {p d x : ℕ}
    (hx : ∀ j < w, p+d ≤ cnt (c (j+1)) x - (s+j)) :
    vol c s w (p+d) ≤ vol c s w p * fac x ^ (w*d) := by
  rw [vol_add, mul_comm w, pow_mul, ← Finset.card_range w, ← Finset.prod_const, Finset.card_range]
  apply mul_le_mul_of_nonneg_left _ (H.box _ _).1
  have hp (j i : ℕ) : 0 < c j i := (Nat.succ_pos _).trans_le ((H.good j).lb i)
  refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg (fun _ _ => (fac_box _ (hp _ _)).1)) ?_
  intro j hj
  rw [Finset.mem_range] at hj
  rw [← Finset.card_range d, ← Finset.prod_const, Finset.card_range]
  refine Finset.prod_le_prod (fun _ _ => (fac_box _ (hp _ _)).1) ?_
  intro i hi
  rw [Finset.mem_range] at hi
  exact fac_mono (hp _ _) ((count_spec (H.good _) x _).2 (by have := hx j hj; omega))

theorem bern (x : ℚ) (h : 0 ≤ 1+x) (n : ℕ) : 1+n*x ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have := mul_le_mul_of_nonneg_right ih h
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) n) (sq_nonneg x)]

theorem floor_box (u v : ℕ) (hv : 0 < v) :
    (↑(u/v:ℕ):ℚ)*v ≤ u ∧ (u:ℚ) < ((↑(u/v:ℕ):ℚ)+1)*v := by
  exact ⟨by exact_mod_cast Nat.div_mul_le_self u v, by
    exact_mod_cast (show u < (u/v+1)*v by
      rw [add_mul,one_mul]
      have := Nat.mod_lt u hv
      have := Nat.mod_add_div' u v
      omega)⟩

theorem round_box (u v : ℕ) (hv : 0 < v) :
    (u:ℚ) ≤ (roundUp u v:ℚ)*v ∧ (roundUp u v:ℚ)*v < (u:ℚ)+v := by
  have := Nat.mod_lt (u+v-1) hv
  have := Nat.mod_add_div' (u+v-1) v
  unfold roundUp
  constructor
  · exact_mod_cast (by omega : u ≤ (u+v-1)/v*v)
  · exact_mod_cast (by omega : (u+v-1)/v*v < u+v)

theorem round_le {u v a : ℕ} (hv : 0 < v) (h : u ≤ a*v) :
    roundUp u v ≤ a := by
  apply (Nat.div_le_iff_le_mul hv).2
  omega

theorem Qpos : 0 < Q := by decide
theorem Qrat : (0 : ℚ) < Q := by exact_mod_cast Qpos

theorem updD_le (d y q : ℕ) : updD d y q ≤ d := by
  have := Nat.mul_le_mul_left d (Nat.sub_le y q)
  exact Nat.div_le_of_le_mul (by rwa [mul_comm y])

theorem updE_le (e x p : ℕ) (hx : 0 < x) : updE e x p ≤ e :=
  round_le (by omega : 0 < x+p) (Nat.mul_le_mul_left _ (by omega))

theorem D_bound (d y q : ℕ) (hy : 0 < y) :
    (updD d y q:ℚ) ≤ (d:ℚ) * (fac y)^q := by
  have hy' : (0:ℚ) < y := by exact_mod_cast hy
  by_cases h : q ≤ y
  · have hu := (floor_box (d*(y-q)) y hy).1
    rw [Nat.cast_mul, Nat.cast_sub h] at hu
    have hf := bern (-(1/(y:ℚ))) (by rw [← sub_eq_add_neg]; exact (fac_box y hy).1) q
    rw [← sub_eq_add_neg] at hf
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))
    apply le_of_mul_le_mul_right _ hy'
    unfold updD
    refine hu.trans_eq ?_
    field_simp; ring
  · simp only [updD, Nat.sub_eq_zero_of_le (le_of_not_ge h), mul_zero, Nat.zero_div,
      Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (fac_box _ hy).1 _)

theorem E_bound (e x p : ℕ) (hx : 0 < x) :
    (e:ℚ) * (fac x)^p ≤ (updE e x p:ℚ) := by
  have hx' : (0:ℚ) < x := by exact_mod_cast hx
  have hh : fac x * (1+1/(x:ℚ)) ≤ 1 := by
    unfold fac
    nlinarith [sq_nonneg (1/(x:ℚ))]
  have hp := pow_le_pow_left₀ (mul_nonneg (fac_box x hx).1 (by positivity)) hh p
  rw [mul_pow, one_pow] at hp
  have hb := bern (1/(x:ℚ)) (by positivity) p
  have h1 := (mul_le_mul_of_nonneg_left hb (pow_nonneg (fac_box _ hx).1 p)).trans hp
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℚ) ≤ (e:ℚ)*x by positivity)
  have h3 := (round_box (e*x) (x+p) (by omega)).1
  rw [Nat.cast_add,Nat.cast_mul] at h3
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < (x:ℚ)+p by positivity)
  refine le_trans ?_ h3
  rw [mul_one] at h2
  convert h2 using 1
  field_simp

theorem bot_le (n x d : ℕ) (hd : d ≤ Q) : bot n x d ≤ n :=
  round_le Qpos (Nat.mul_le_mul (min_le_left _ _) hd)

theorem bot_ok (n x d v : ℕ) (h : (min n x : ℕ) * (d : ℚ) ≤ (v : ℚ) * Q) :
    bot n x d ≤ v :=
  round_le Qpos (by exact_mod_cast h)

theorem top_ok (m e f v : ℕ) (hv : v ≤ m)
    (h : (v : ℚ)*Q ≤ (m : ℚ)*e + (f : ℚ)*Q) : v ≤ top m e f := by
  refine le_min hv ?_
  have ht := (floor_box (m*e) Q Qpos).2
  rw [Nat.cast_mul] at ht
  have h1 : (v:ℚ) < (↑(m*e/Q:ℕ):ℚ)+f+1 := by
    apply lt_of_mul_lt_mul_right _ Qrat.le
    linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast h1)

/-! Invariants for the exact part of a block. -/
structure Exact (a : ℕ → ℕ) (n v : ℕ) : Prop where
  len : n = cnt a K
  vals : ∀ i < n, digit 16 v i = a i

structure Grid (a : ℕ → ℕ) (u : ℕ) (n : ℕ) : Prop where
  bounds : ∀ i < n, lo u i ≤ cnt a (X (i+1)) ∧
    cnt a (X (i+1)) ≤ hi u i ∧ hi u i < Dbase

structure Valid (a : ℕ → ℕ) (d : Data) : Prop where
  small : Exact a d.n d.v
  grid : Grid a d.u W

theorem Grid.fits {u n : ℕ} (h : Grid a u n) : Fits (2*n) u := by
  intro i hi
  obtain ⟨hl,hm,hu⟩ := h.bounds (i/2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one i with h|h
  · rw [show i = 2*(i/2) by omega]
    exact hl.trans_lt (hm.trans_lt hu)
  · rw [show i = 2*(i/2)+1 by omega]
    exact hu

theorem count_le (ha : Good a) (x : ℕ) : cnt a x ≤ x := by
  by_contra! h
  exact (Nat.not_succ_le_self _) ((ha.lb x).trans ((count_spec ha _ _).2 h))

theorem Klt : K < 65536 := by decide

theorem Valid.drop {d : Data} (ha : Good a) (hd : Valid a d)
    {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ K) :
    Valid (deleteEvery a k) ⟨shrink k d.n,del d.v d.n k,vec k maskW d.u⟩ := by
  have hn : d.n < 65536 := hd.small.len.trans_lt ((count_le ha K).trans_lt Klt)
  constructor
  · constructor
    · exact (congrArg (shrink k) hd.small.len).trans (count_drop ha hk _).symm
    · intro i hi
      rw [del_ok hk hn _ hi, hd.small.vals _ ((shrink_spec hk _ _).2 hi)]
      rfl
  · constructor
    intro i hi
    have hh := hd.grid.bounds i hi
    simp only [lo,OMA.S_oeis_a341883.hi, count_drop ha hk, maskW_eq, vec_ok hk (hk'.trans_lt Klt) _ _ hd.grid.fits _
      (by omega : 2*i < 2*W), vec_ok hk (hk'.trans_lt Klt) _ _ hd.grid.fits _
      (by omega : 2*i+1 < 2*W)]
    exact ⟨shrink_mono _ hk hh.1, shrink_mono _ hk hh.2.1,
      (Nat.sub_le _ _).trans_lt hh.2.2⟩

def Ready (a : ℕ → ℕ) (s n : ℕ) := s+1 < a s ∨ (s = 1 ∧ a s = 2 ∧ 4 ≤ n)

theorem front_ok (fuel : ℕ) (d : Data) (ha : Good a) (hab : Pass a s b)
    (hd : Valid a d) (hr : Ready a s d.n) (hf : d.n ≤ s+fuel) :
    ∃ u, Valid u (front fuel s d) ∧ Tail u (max s (front fuel s d).n) b ∧
      (d.n ≤ s → u = a) ∧ min s d.n ≤ (front fuel s d).n := by
  induction fuel generalizing a s d with
  | zero =>
    have h : d.n ≤ s := by omega
    change ∃ u, Valid u d ∧ Tail u (max s d.n) b ∧ _
    rw [max_eq_left h]
    exact ⟨a,hd,⟨ha,hab,by unfold Ready at hr; omega⟩,fun _ => rfl, min_le_right _ _⟩
  | succ fuel ih =>
    by_cases hs : s < d.n
    · let k := a s
      have hk : 2 ≤ k := by unfold k; unfold Ready at hr; omega
      have hk' : k ≤ K := (count_spec ha K _).2 (hd.small.len ▸ hs)
      let t : Data := ⟨shrink k d.n, del d.v d.n k, vec k maskW d.u⟩
      have hblt : Nat.blt s d.n = true := Nat.blt_eq.mpr hs
      have he : front (fuel+1) s d = front fuel (s+1) t := by
        unfold front
        simp only [hblt, ↓reduceIte, hd.small.vals _ hs]
        rfl
      have hn : s+1 ≤ t.n := by
        rcases hr with h|⟨h1,h2,h3⟩
        · exact (shrink_spec hk d.n s).1 (by
            rw [Nat.div_eq_of_lt (show s < k-1 by unfold k; omega), add_zero]; exact hs)
        · change s+1 ≤ shrink k d.n
          rw [h1]
          refine le_trans ?_ (shrink_mono _ hk h3)
          rw [show k = 2 from h2]
          decide
      have hr' : Ready (deleteEvery a k) (s+1) t.n := by
        left
        unfold deleteEvery
        rcases hr with h|⟨h1,h2,h3⟩
        · exact lt_of_le_of_lt h (ha.1 (lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)))
        · rw [show k = 2 from h2, h1]
          exact lt_of_lt_of_le (by decide : 1+1+1 < 4+1) (ha.lb _)
      have ht : t.n ≤ d.n := Nat.sub_le _ _
      obtain ⟨u,hu,htail,_,hmin⟩ := ih t (delete_good ha _) hab.step (hd.drop ha hk hk') hr' (by omega)
      rw [he]
      have hnu : s+1 ≤ (front fuel (s+1) t).n := by
        omega
      rw [max_eq_right (by omega : s ≤ (front fuel (s+1) t).n)]
      rw [max_eq_right hnu] at htail
      exact ⟨u,hu,htail,by omega,by omega⟩
    · have hblt : Nat.blt s d.n = false := by
        cases hb : Nat.blt s d.n
        · rfl
        · exact (hs (Nat.blt_eq.mp hb)).elim
      have he : front (fuel+1) s d = d := by
        unfold front; simp [hblt]
      rw [he,max_eq_left (by omega : d.n ≤ s)]
      exact ⟨a,hd,⟨ha,hab,by unfold Ready at hr; omega⟩,fun _ => rfl, min_le_right _ _⟩

theorem Xmono : Monotone X := by
  apply monotone_nat_of_le_succ
  intro i
  exact Nat.le_add_right (X i) ((X i+23)/24)

theorem Xpos (i : ℕ) : 0 < X i :=
  lt_of_lt_of_le (by decide : 0 < X 0) (Xmono (Nat.zero_le i))

set_option maxRecDepth 10000 in
theorem Xlimit : X W < Dbase := by decide +kernel

theorem Xlt {i : ℕ} (h : i ≤ W) : X i < Dbase := (Xmono h).trans_lt Xlimit

structure Point (c : ℕ → ℕ → ℕ) (s w i q p d e f : ℕ) : Prop where
  cover : ∀ j < w, cnt (c (j+1)) (X i) ≤ s+j+q
  inside : ∀ j < w, p ≤ cnt (c (j+1)) (X i) - (s+j)
  low : (d : ℚ) ≤ Q * vol c s w q
  high : (Q : ℚ) * vol c s w p ≤ e
  cap : e ≤ Q
  err : f = w*p

variable {i q p d e f : ℕ}

theorem Point.dle (h : Point c s w i q p d e f) (H : Batch c s w) : d ≤ Q := by
  have := h.low.trans (mul_le_of_le_one_right Qrat.le (H.box _ _).2)
  exact_mod_cast this

theorem Point.flt (h : Point c s w i q p d e f) (H : Batch c s w) (hw : i ≤ W) :
    f < 2^72 := by
  have hp := h.inside 0 H.pos
  have h1 := count_le (H.good (0+1)) (X i)
  have h2 := Xlt hw
  rw [h.err]
  have hl : 65536 * Dbase = 2^72 := by decide
  rw [← hl]
  exact (Nat.mul_le_mul_right p H.small).trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by decide))

theorem Point.bot (h : Point c s w i q p d e f) (H : Batch c s w)
    (z n : ℕ) (hn : n ≤ cnt (c 0) z) :
    OMA.S_oeis_a341883.bot n (X i) d ≤ cnt (c w) z := by
  apply bot_ok
  have h1 := H.lower q (X i) z (min n (X i)) h.cover
    ((min_le_left _ _).trans hn) (min_le_right _ _) w le_rfl
  have h2 := mul_le_mul_of_nonneg_left h.low (Nat.cast_nonneg (α := ℚ) (min n (X i)))
  have h3 := mul_le_mul_of_nonneg_right h1 Qrat.le
  linarith

theorem Point.top (h : Point c s w i q p d e f) (H : Batch c s w)
    (z m : ℕ) (hm : cnt (c 0) z ≤ m) :
    cnt (c w) z ≤ OMA.S_oeis_a341883.top m e f := by
  apply top_ok _ _ _ _ ((H.mono (Nat.zero_le w) le_rfl z).trans hm)
  rw [h.err]
  have h1 := mul_le_mul_of_nonneg_right (H.upper p z m hm w le_rfl) Qrat.le
  have h2 := mul_le_mul_of_nonneg_left h.high (Nat.cast_nonneg (α := ℚ) m)
  linarith

theorem Point.next (h : Point c s w i q p d e f) (H : Batch c s w)
    (q' p' : ℕ) (hq : q ≤ q') (hp : p ≤ p')
    (h1 : ∀ j < w, cnt (c (j+1)) (X (i+1)) ≤ s+j+q')
    (h2 : ∀ j < w, p' ≤ cnt (c (j+1)) (X (i+1)) - (s+j)) :
    Point c s w (i+1) q' p' (updD d (X i) (w*(q'-q)))
      (updE e (X (i+1)) (w*(p'-p))) (w*p') := by
  refine ⟨h1,h2,?_,?_,(updE_le _ _ _ (Xpos _)).trans h.cap,rfl⟩
  · have hV := vol_low H h.cover (Xpos i) (q'-q)
    rw [Nat.add_sub_of_le hq] at hV
    have hD := D_bound d (X i) (w*(q'-q)) (Xpos _)
    refine hD.trans ((mul_le_mul_of_nonneg_right h.low
      (pow_nonneg (fac_box _ (Xpos i)).1 _)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hV Qrat.le
  · have hV := vol_high H (p := p) (d := p'-p) (x := X (i+1))
      (by rw [Nat.add_sub_of_le hp]; exact h2)
    rw [Nat.add_sub_of_le hp] at hV
    refine (mul_le_mul_of_nonneg_left hV Qrat.le).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h.high
      (pow_nonneg (fac_box _ (Xpos _)).1 _)).trans (E_bound _ _ _ (Xpos _))


theorem Tail.exact {n v : ℕ} (h : Tail a s b) (hb : Good b) (he : Exact a n v)
    (hn : n ≤ s) : Exact b n v := by
  refine ⟨he.len.trans (pass_fixed h.2.1 h.1 hb K
      (by have := he.len; have := h.2.2; omega)).symm,fun i hi => ?_⟩
  obtain ⟨r, hr⟩ := h.2.1 i
  rw [he.vals i hi]
  exact (rounds_prefix h.1 s r i (by have := h.2.2; omega)).symm.trans (hr r le_rfl)

theorem Batch.exact {n v : ℕ} (H : Batch c s w) (he : Exact (c 0) n v)
    (hn : n ≤ s) (j : ℕ) (hj : j ≤ w) : Exact (c j) n v := by
  induction j with
  | zero => exact he
  | succ j ih => exact (H.tails j hj).exact (H.good _) (ih (by omega)) (by omega)


theorem gen_gap (g i : ℕ) (hg : 1 ≤ g) (hi : 2 ≤ i) : i+1 < generation g i := by
  have hm : Monotone (fun j => generation j i) :=
    monotone_nat_of_le_succ (fun j => generation_mono j i)
  refine lt_of_lt_of_le ?_ (hm hg)
  obtain ⟨j,hj,he⟩ := rounds_le (deleteEvery (fun i => i+1) 2) 2 i i
  change i+1 < sieveRounds (deleteEvery (fun i => i+1) 2) 2 i i
  rw [he]
  simp [deleteEvery]
  omega



theorem cnt_mono (ha : Good a) : Monotone (cnt a) := by
  intro x y h
  by_contra! hh
  have := (count_spec ha x _).2 hh
  exact lt_irrefl _ ((count_spec ha y _).1 (this.trans h))

/-! Soundness of Okasaki-queue `sweepFast` and binary-tree `packTree` / `unpackTree`. -/
def UGrid (a : ℕ → ℕ) : ℕ → UNode → Prop
  | _, .nil => True
  | i, .cons lo hi tl => lo ≤ cnt a (X (i+1)) ∧ cnt a (X (i+1)) ≤ hi ∧ hi < Dbase ∧ UGrid a (i+1) tl

def UGridRev (a : ℕ → ℕ) : ℕ → UNode → Prop
  | 0, .nil => True
  | i + 1, .cons lo hi tl => lo ≤ cnt a (X (i+1)) ∧ cnt a (X (i+1)) ≤ hi ∧ hi < Dbase ∧ UGridRev a i tl
  | _, _ => False

def XList : ℕ → List ℕ → Prop
  | _, [] => True
  | i, x :: xs => x = X i ∧ XList (i + 1) xs

theorem buildX_ok (n i : ℕ) : XList i (buildX n (X i)) ∧ (buildX n (X i)).length = n + 1 := by
  induction n generalizing i with
  | zero => exact ⟨⟨rfl, trivial⟩, rfl⟩
  | succ n ih =>
    have hstep : Nat.add (X i) (Nat.div (Nat.add (X i) 23) 24) = X (i + 1) := rfl
    have h := ih (i + 1)
    rw [buildX, hstep]
    exact ⟨⟨rfl, h.1⟩, by simp [h.2]⟩

theorem Xs_ok : XList 0 Xs ∧ Xs.length = W + 1 := buildX_ok W 0

theorem UNode.len_revAux (u acc : UNode) : (u.revAux acc).len = u.len + acc.len := by
  induction u generalizing acc with
  | nil => simp [UNode.revAux, UNode.len]
  | cons a b tl ih => simp [UNode.revAux, UNode.len, ih]; omega

theorem UGridRev_revAux {a : ℕ → ℕ} {i : ℕ} {acc rest : UNode}
    (h1 : UGridRev a i acc) (h2 : UGrid a i rest) : UGrid a 0 (acc.revAux rest) := by
  induction acc generalizing i rest with
  | nil =>
    cases i with
    | zero => exact h2
    | succ => exact h1.elim
  | cons lo hi tl ih =>
    cases i with
    | zero => exact h1.elim
    | succ i =>
      obtain ⟨hlo, hhi, hdb, htl⟩ := h1
      exact ih htl ⟨hlo, hhi, hdb, h2⟩

theorem UGrid.hiAt_ok {a : ℕ → ℕ} {i : ℕ} {u : UNode} (h : UGrid a i u)
    {k : ℕ} (hk : k < u.len) : cnt a (X (i + k + 1)) ≤ u.hiAt k := by
  induction u generalizing i k with
  | nil => simp [UNode.len] at hk
  | cons lo hi tl ih =>
    cases k with
    | zero => simpa [UNode.hiAt] using h.2.1
    | succ k =>
      simp only [UNode.len] at hk
      have hih := ih h.2.2.2 (k := k) (by omega)
      simpa [UNode.hiAt, Nat.add_assoc, Nat.add_comm 1 k] using hih

def LItem (c : ℕ → ℕ → ℕ) (s w x d : ℕ) : Prop :=
  ∃ j q p e f, x = X j ∧ Point c s w j q p d e f

def LValid (c : ℕ → ℕ → ℕ) (s w : ℕ) : LNode → Prop
  | .nil => True
  | .cons x d tl => LItem c s w x d ∧ LValid c s w tl

theorem LValid_revAux {c : ℕ → ℕ → ℕ} {s w : ℕ} {u acc : LNode}
    (h1 : LValid c s w u) (h2 : LValid c s w acc) : LValid c s w (u.revAux acc) := by
  induction u generalizing acc with
  | nil => exact h2
  | cons x d tl ih => exact ih h1.2 ⟨h1.1, h2⟩

theorem dropL_ok {c : ℕ → ℕ → ℕ} {s w : ℕ} {P : UNode → Prop}
    (n fuel hx hd : ℕ) (lf lb : LNode) (k : ℕ → ℕ → LNode → LNode → UNode)
    (hh : LItem c s w hx hd) (hf : LValid c s w lf) (hb : LValid c s w lb)
    (hk : ∀ x d lf' lb', LItem c s w x d → LValid c s w lf' → LValid c s w lb' → P (k x d lf' lb')) :
    P (dropL n fuel hx hd lf lb k) := by
  induction fuel generalizing hx hd lf lb with
  | zero => exact hk hx hd lf lb hh hf hb
  | succ fuel ih =>
    cases lf with
    | nil =>
      cases lb with
      | nil => exact hk hx hd .nil .nil hh trivial trivial
      | cons bx bd btl =>
        dsimp only [dropL]
        split
        · have hrev : LValid c s w ((LNode.cons bx bd btl).revAux .nil) := LValid_revAux hb trivial
          split
          · exact hk hx hd .nil .nil hh trivial trivial
          · rename_i x2 d2 tl hmatch
            rw [hmatch] at hrev
            exact ih x2 d2 tl .nil hrev.1 hrev.2 trivial
        · exact hk hx hd .nil (.cons bx bd btl) hh trivial hb
    | cons x2 d2 tl =>
      dsimp only [dropL]
      split
      · exact ih x2 d2 tl lb hf.1 hf.2 hb
      · exact hk hx hd (.cons x2 d2 tl) lb hh hf hb

def RItem (c : ℕ → ℕ → ℕ) (s w e f : ℕ) : Prop :=
  ∃ j q p d, Point c s w j q p d e f

def RValid (c : ℕ → ℕ → ℕ) (s w : ℕ) : RNode → Prop
  | .nil => True
  | .cons _ e f tl => RItem c s w e f ∧ RValid c s w tl

theorem RValid_revAux {c : ℕ → ℕ → ℕ} {s w : ℕ} {u acc : RNode}
    (h1 : RValid c s w u) (h2 : RValid c s w acc) : RValid c s w (u.revAux acc) := by
  induction u generalizing acc with
  | nil => exact h2
  | cons x e f tl ih => exact ih h1.2 ⟨h1.1, h2⟩

theorem dropR_ok {c : ℕ → ℕ → ℕ} {s w : ℕ} {P : UNode → Prop}
    (m fuel hx he hf : ℕ) (rf rb : RNode) (k : ℕ → ℕ → ℕ → RNode → RNode → UNode)
    (hh : RItem c s w he hf) (hrf : RValid c s w rf) (hrb : RValid c s w rb)
    (hk : ∀ x e f rf' rb', RItem c s w e f → RValid c s w rf' → RValid c s w rb' → P (k x e f rf' rb')) :
    P (dropR m fuel hx he hf rf rb k) := by
  induction fuel generalizing hx he hf rf rb with
  | zero => exact hk hx he hf rf rb hh hrf hrb
  | succ fuel ih =>
    cases rf with
    | nil =>
      cases rb with
      | nil => exact hk hx he hf .nil .nil hh trivial trivial
      | cons bx be bf btl =>
        dsimp only [dropR]
        have hrev : RValid c s w ((RNode.cons bx be bf btl).revAux .nil) := RValid_revAux hrb trivial
        split
        · exact hk hx he hf .nil .nil hh trivial trivial
        · rename_i x2 e2 f2 tl hmatch
          rw [hmatch] at hrev
          split
          · exact ih x2 e2 f2 tl .nil hrev.1 hrev.2 trivial
          · exact hk hx he hf (.cons x2 e2 f2 tl) .nil hh hrev trivial
    | cons x2 e2 f2 tl =>
      dsimp only [dropR]
      split
      · exact ih x2 e2 f2 tl rb hrf.1 hrf.2 hrb
      · exact hk hx he hf (.cons x2 e2 f2 tl) rb hh hrf hrb

theorem sweepLoop_ok (H : Batch c s w) (i : ℕ)
    (us : UNode) (xs : List ℕ)
    (ta tb q p di ei lhx lhd : ℕ) (lf lb : LNode)
    (rhx rhe rhf : ℕ) (rf rb : RNode) (acc : UNode)
    (hu : UGrid (c 0) i us) (hxs : XList i xs) (hlen : us.len + 1 ≤ xs.length)
    (hpt : Point c s w i q p di ei (w * p))
    (hlo : ta ≤ cnt (c w) (X i)) (hhi : tb < Dbase)
    (hlh : LItem c s w lhx lhd) (hlf : LValid c s w lf) (hlb : LValid c s w lb)
    (hrh : RItem c s w rhe rhf) (hrf : RValid c s w rf) (hrb : RValid c s w rb)
    (hacc : UGridRev (c w) i acc) (hacclen : acc.len = i) :
    let res := sweepLoop s w (Nat.sub (Nat.add s w) 1) (Nat.beq w 1) us xs
      ta tb q p di ei lhx lhd lf lb rhx rhe rhf rf rb acc
    UGrid (c w) 0 res ∧ res.len = i + us.len := by
  induction us generalizing i xs ta tb q p di ei lhx lhd lf lb rhx rhe rhf rf rb acc with
  | nil =>
    simp only [sweepLoop, UNode.len, add_zero]
    exact ⟨UGridRev_revAux hacc trivial, by rw [UNode.len_revAux, UNode.len, add_zero, hacclen]⟩
  | cons n m us ih =>
    cases xs with
    | nil => simp [UNode.len] at hlen
    | cons xi xs1 =>
      cases xs1 with
      | nil => simp [UNode.len] at hlen
      | cons xi1 xs2 =>
        dsimp only [sweepLoop]
        obtain ⟨hxi, hxi1, hxs2⟩ := hxs
        obtain ⟨hn_le, hm_ge, hm_db, hus⟩ := hu
        apply dropL_ok (P := fun r => UGrid (c w) 0 r ∧ r.len = i + (UNode.cons n m us).len) n W lhx lhd lf lb _ hlh hlf hlb
        intro xl dl lf1 lb1 hl_it hlf1 hlb1
        apply dropR_ok (P := fun r => UGrid (c w) 0 r ∧ r.len = i + (UNode.cons n m us).len) m W rhx rhe rhf rf rb _ hrh hrf hrb
        intro xr er fr rf1 rb1 hr_it hrf1 hrb1
        obtain ⟨jl, ql, pl, el, fl, rfl, hPL⟩ := hl_it
        obtain ⟨jr, qr, pr, dr, hPR⟩ := hr_it
        let a := nmax ta (botF n (X jl) dl)
        let b := nmax tb (topF m er fr)
        let q' := nmax q (Nat.sub (if Nat.beq w 1 then b else m) s)
        let p' := nmax p (Nat.sub a (Nat.sub (Nat.add s w) 1))
        let d' := updDF di xi (Nat.mul w (Nat.sub q' q))
        let e' := updEF ei xi1 (Nat.mul w (Nat.sub p' p))
        let f' := Nat.mul w p'
        have ha : a ≤ cnt (c w) (X (i + 1)) := by
          change nmax ta (botF n (X jl) dl) ≤ _
          rw [nmax_eq, botF_eq]
          exact max_le (hlo.trans (cnt_mono (H.good _) (Xmono (by omega)))) (hPL.bot H _ _ hn_le)
        have hb : cnt (c w) (X (i + 1)) ≤ b := by
          change _ ≤ nmax tb (topF m er fr)
          rw [nmax_eq, topF_eq]
          exact (hPR.top H _ _ hm_ge).trans (le_max_right _ _)
        have hb' : b < Dbase := by
          change nmax tb (topF m er fr) < _
          rw [nmax_eq, topF_eq]
          exact max_lt hhi ((show top m er fr ≤ m from min_le_left _ _).trans_lt hm_db)
        have hq_le : q ≤ q' := by
          change q ≤ nmax q _
          rw [nmax_eq]; exact le_max_left _ _
        have hp_le : p ≤ p' := by
          change p ≤ nmax p _
          rw [nmax_eq]; exact le_max_left _ _
        have hq (j : ℕ) (hj : j < w) : cnt (c (j + 1)) (X (i + 1)) ≤ s + j + q' := by
          have h1 : (if Nat.beq w 1 then b else m) - s ≤ q' := by
            change _ ≤ nmax q _; rw [nmax_eq]; exact le_max_right _ _
          cases hbeq : Nat.beq w 1
          · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h1
            have := (H.mono (Nat.zero_le (j + 1)) hj _).trans hm_ge
            omega
          · simp only [hbeq, ↓reduceIte] at h1
            have hw1 : w = 1 := Nat.eq_of_beq_eq_true hbeq
            rw [show j + 1 = w by omega]
            omega
        have hp (j : ℕ) (hj : j < w) : p' ≤ cnt (c (j + 1)) (X (i + 1)) - (s + j) := by
          have h1 := hpt.inside j hj
          have h2 := cnt_mono (H.good (j + 1)) (Xmono (show i ≤ i + 1 by omega))
          have h3 := H.mono (show j + 1 ≤ w from hj) le_rfl (X (i + 1))
          have h4 : p' = max p (a - (s + w - 1)) := by
            change nmax p (Nat.sub a (Nat.sub (Nat.add s w) 1)) = _; rw [nmax_eq]; rfl
          rw [h4]
          omega
        have hpt' : Point c s w (i + 1) q' p' d' e' f' := by
          have hnext := hpt.next H q' p' hq_le hp_le hq hp
          change Point c s w (i + 1) q' p' (updDF di xi (Nat.mul w (Nat.sub q' q)))
            (updEF ei xi1 (Nat.mul w (Nat.sub p' p))) (Nat.mul w p')
          rw [hxi, hxi1, updDF_eq, updEF_eq]
          exact hnext
        have hres := ih (i + 1) (xi1 :: xs2) a b q' p' d' e' (X jl) dl lf1 (.cons xi1 d' lb1)
          xr er fr rf1 (.cons xi1 e' f' rb1) (.cons a b acc)
          hus ⟨hxi1, hxs2⟩ (by simp [UNode.len] at hlen ⊢; omega)
          hpt' ha hb' ⟨jl, ql, pl, el, fl, rfl, hPL⟩ hlf1 ⟨⟨i + 1, q', p', e', f', hxi1, hpt'⟩, hlb1⟩
          ⟨jr, qr, pr, dr, hPR⟩ hrf1 ⟨⟨i + 1, q', p', d', hpt'⟩, hrb1⟩
          ⟨ha, hb, hb', hacc⟩ (by simp [UNode.len, hacclen])
        exact ⟨hres.1, hres.2.trans (by simp only [UNode.len]; omega)⟩

theorem Batch.resultFast (H : Batch c s w) {n v : ℕ} {u : UNode}
    (he : Exact (c 0) n v) (hg : UGrid (c 0) 0 u) (hlen : u.len = W) (hn : n ≤ s) :
    Exact (c w) n v ∧ UGrid (c w) 0 (sweepFast s w n u) ∧ (sweepFast s w n u).len = W := by
  have hp0 : Point c s w 0 0 0 Q Q 0 := by
    constructor
    · intro j hj
      have hh := (H.exact he hn (j + 1) hj).len
      change cnt _ K ≤ _
      omega
    · intro j _; omega
    · simp [vol, coeff]
    · simp [vol, coeff]
    · exact le_rfl
    · simp
  have hl := (H.exact he hn w le_rfl).len
  have h0 := sweepLoop_ok H 0 u Xs n n 0 0 Qlit Qlit K Qlit .nil .nil K Qlit 0 .nil .nil .nil
    hg Xs_ok.1 (by rw [hlen, Xs_ok.2]) (by rw [Qlit_eq, mul_zero]; exact hp0)
    hl.le (he.len.trans_lt ((count_le (H.good _) _).trans_lt (by decide)))
    ⟨0, 0, 0, Q, 0, rfl, by rw [Qlit_eq]; exact hp0⟩ trivial trivial
    ⟨0, 0, 0, Q, by rw [Qlit_eq]; exact hp0⟩ trivial trivial
    trivial rfl
  refine ⟨H.exact he hn _ le_rfl, h0.1, h0.2.trans (by rw [zero_add, hlen])⟩

theorem packTree_ok (a : ℕ → ℕ) (b : ℕ) : ∀ (i n : ℕ) (u : UNode),
    1 ≤ n → n ≤ 2 ^ b → n ≤ u.len → UGrid a i u →
    let res := packTree b n u
    res.1 < radix 144 (2 * n) ∧
    (∀ j < n, lo res.1 j ≤ cnt a (X (i + j + 1)) ∧ cnt a (X (i + j + 1)) ≤ hi res.1 j ∧ hi res.1 j < Dbase) ∧
    UGrid a (i + n) res.2 ∧ res.2.len + n = u.len := by
  induction b with
  | zero =>
    intro i n u hn hb hlen hg
    have hn1 : n = 1 := by omega
    subst hn1
    cases u with
    | nil => simp [UNode.len] at hlen
    | cons lo0 hi0 tl =>
      obtain ⟨hlo, hhi, hdb, htl⟩ := hg
      have hlo_lt : lo0 < radix 144 1 := (hlo.trans_lt (hhi.trans_lt hdb)).trans_le (by decide)
      have hhi_lt : hi0 < radix 144 1 := hdb.trans_le (by decide)
      have hcat : Nat.add lo0 (Nat.shiftLeft hi0 144) = catD 144 1 lo0 hi0 := rfl
      dsimp only [packTree]
      rw [hcat, show 2 * 1 = 1 + 1 from rfl]
      refine ⟨cat_bound hlo_lt hhi_lt, ?_, htl, by simp [UNode.len]⟩
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      have hlo_eq : lo (catD 144 1 lo0 hi0) 0 = lo0 := by
        unfold lo
        rw [mul_zero, cat_low _ hlo_lt (by decide)]
        simpa [digit] using Nat.mod_eq_of_lt (show lo0 < 2^144 from hlo_lt)
      have hhi_eq : hi (catD 144 1 lo0 hi0) 0 = hi0 := by
        unfold hi
        rw [mul_zero, zero_add]
        change digit 144 (catD 144 1 lo0 hi0) (1 + 0) = hi0
        rw [cat_high _ _ hlo_lt]
        simpa [digit] using Nat.mod_eq_of_lt (show hi0 < 2^144 from hhi_lt)
      rw [hlo_eq, hhi_eq, add_zero]
      exact ⟨hlo, hhi, hdb⟩
  | succ b ih =>
    intro i n u hn hb hlen hg
    dsimp only [packTree]
    cases hle : Nat.ble n 1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hn2 : 2 ≤ n := by
        by_contra! hlt
        have := Nat.ble_eq.mpr (show n ≤ 1 by omega)
        rw [this] at hle; contradiction
      let l := n / 2
      have hl_eq : Nat.div n 2 = l := rfl
      have hsub_eq : Nat.sub n l = n - l := rfl
      have hl1 : 1 ≤ l := by omega
      have hlb : l ≤ 2 ^ b := by rw [pow_succ] at hb; omega
      have hr1 : 1 ≤ n - l := by omega
      have hrb : n - l ≤ 2 ^ b := by rw [pow_succ] at hb; omega
      have hL := ih i l u hl1 hlb (by omega) hg
      have hR := ih (i + l) (n - l) (packTree b l u).2 hr1 hrb (by omega) hL.2.2.1
      have hcat : Nat.add (packTree b l u).1 (Nat.shiftLeft (packTree b (n - l) (packTree b l u).2).1 (Nat.mul 288 l)) =
          catD 144 (2 * l) (packTree b l u).1 (packTree b (n - l) (packTree b l u).2).1 := by
        unfold catD; congr 1; congr 1; change 288 * l = 144 * (2 * l); omega
      rw [hl_eq, hsub_eq, hcat]
      have h2n : 2 * n = 2 * l + 2 * (n - l) := by omega
      refine ⟨h2n ▸ cat_bound hL.1 hR.1, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hjl : j < l
        · have hlo_e : lo (catD 144 (2 * l) (packTree b l u).1 (packTree b (n - l) (packTree b l u).2).1) j = lo (packTree b l u).1 j :=
            cat_low _ hL.1 (by omega)
          have hhi_e : hi (catD 144 (2 * l) (packTree b l u).1 (packTree b (n - l) (packTree b l u).2).1) j = hi (packTree b l u).1 j :=
            cat_low _ hL.1 (by omega)
          rw [hlo_e, hhi_e]
          exact hL.2.1 j hjl
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show l ≤ j by omega)
          have hlo_e : lo (catD 144 (2 * l) (packTree b l u).1 (packTree b (n - l) (packTree b l u).2).1) (l + k) =
              lo (packTree b (n - l) (packTree b l u).2).1 k := by
            unfold lo; rw [Nat.mul_add]; exact cat_high _ _ hL.1
          have hhi_e : hi (catD 144 (2 * l) (packTree b l u).1 (packTree b (n - l) (packTree b l u).2).1) (l + k) =
              hi (packTree b (n - l) (packTree b l u).2).1 k := by
            unfold hi; rw [Nat.mul_add, Nat.add_assoc]; exact cat_high _ _ hL.1
          rw [hlo_e, hhi_e, ← Nat.add_assoc i l k]
          exact hR.2.1 k (by omega)
      · rw [show i + n = i + l + (n - l) by omega]; exact hR.2.2.1
      · omega
    · simp only [↓reduceIte]
      have hn1 : n = 1 := by have := Nat.le_of_ble_eq_true hle; omega
      subst hn1
      cases u with
      | nil => simp [UNode.len] at hlen
      | cons lo0 hi0 tl =>
        obtain ⟨hlo, hhi, hdb, htl⟩ := hg
        have hlo_lt : lo0 < radix 144 1 := (hlo.trans_lt (hhi.trans_lt hdb)).trans_le (by decide)
        have hhi_lt : hi0 < radix 144 1 := hdb.trans_le (by decide)
        have hcat : Nat.add lo0 (Nat.shiftLeft hi0 144) = catD 144 1 lo0 hi0 := rfl
        dsimp only
        rw [hcat, show 2 * 1 = 1 + 1 from rfl]
        refine ⟨cat_bound hlo_lt hhi_lt, ?_, htl, by simp [UNode.len]⟩
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        have hlo_eq : lo (catD 144 1 lo0 hi0) 0 = lo0 := by
          unfold lo; rw [mul_zero, cat_low _ hlo_lt (by decide)]
          simpa [digit] using Nat.mod_eq_of_lt (show lo0 < 2^144 from hlo_lt)
        have hhi_eq : hi (catD 144 1 lo0 hi0) 0 = hi0 := by
          unfold hi; rw [mul_zero, zero_add]
          change digit 144 (catD 144 1 lo0 hi0) (1 + 0) = hi0
          rw [cat_high _ _ hlo_lt]
          simpa [digit] using Nat.mod_eq_of_lt (show hi0 < 2^144 from hhi_lt)
        rw [hlo_eq, hhi_eq, add_zero]
        exact ⟨hlo, hhi, hdb⟩

theorem unpackTree_ok (a : ℕ → ℕ) (b : ℕ) : ∀ (i n v : ℕ) (acc : UNode),
    1 ≤ n → n ≤ 2 ^ b →
    (∀ j < n, lo v j ≤ cnt a (X (i + j + 1)) ∧ cnt a (X (i + j + 1)) ≤ hi v j ∧ hi v j < Dbase) →
    UGrid a (i + n) acc →
    UGrid a i (unpackTree b n v acc) ∧ (unpackTree b n v acc).len = n + acc.len := by
  induction b with
  | zero =>
    intro i n v acc hn hb hv hacc
    have hn1 : n = 1 := by omega
    subst hn1
    have h0 := hv 0 (by decide)
    have hlo_e : Nat.mod v Rbase = lo v 0 := by
      simp [lo, digit, Rbase]; rfl
    have hhi_e : Nat.mod (Nat.shiftRight v 144) Rbase = hi v 0 := by
      simp [hi, digit, Rbase]; rfl
    dsimp only [unpackTree]
    rw [hlo_e, hhi_e]
    exact ⟨⟨by simpa using h0.1, by simpa using h0.2.1, h0.2.2, hacc⟩, by simp [UNode.len]; omega⟩
  | succ b ih =>
    intro i n v acc hn hb hv hacc
    dsimp only [unpackTree]
    cases hle : Nat.ble n 1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hn2 : 2 ≤ n := by
        by_contra! hlt
        have := Nat.ble_eq.mpr (show n ≤ 1 by omega)
        rw [this] at hle; contradiction
      let l := n / 2
      have hl_eq : Nat.div n 2 = l := rfl
      have hsub_eq : Nat.sub n l = n - l := rfl
      have hl1 : 1 ≤ l := by omega
      have hlb : l ≤ 2 ^ b := by rw [pow_succ] at hb; omega
      have hr1 : 1 ≤ n - l := by omega
      have hrb : n - l ≤ 2 ^ b := by rw [pow_succ] at hb; omega
      have hR := ih (i + l) (n - l) (Nat.shiftRight v (Nat.mul 288 l)) acc hr1 hrb (by
        intro j hj
        have hlo_e : lo (Nat.shiftRight v (Nat.mul 288 l)) j = lo v (l + j) := by
          unfold lo
          have h288 : Nat.mul 288 l = 144 * (2 * l) := by change 288 * l = 144 * (2 * l); omega
          rw [h288]
          change digit 144 (v >>> (144 * (2 * l))) (2 * j) = _
          rw [digit_tail, Nat.mul_add]
        have hhi_e : hi (Nat.shiftRight v (Nat.mul 288 l)) j = hi v (l + j) := by
          unfold hi
          have h288 : Nat.mul 288 l = 144 * (2 * l) := by change 288 * l = 144 * (2 * l); omega
          rw [h288]
          change digit 144 (v >>> (144 * (2 * l))) (2 * j + 1) = _
          rw [digit_tail, Nat.mul_add, Nat.add_assoc]
        rw [hlo_e, hhi_e, Nat.add_assoc i l j]
        exact hv (l + j) (by omega)) (by rw [show i + l + (n - l) = i + n by omega]; exact hacc)
      have hL := ih i l (Nat.mod v (Nat.shiftLeft 1 (Nat.mul 288 l)))
        (unpackTree b (n - l) (Nat.shiftRight v (Nat.mul 288 l)) acc) hl1 hlb (by
        intro j hj
        have hrad : Nat.shiftLeft 1 (Nat.mul 288 l) = radix 144 (2 * l) := by
          unfold radix; congr 1; change 288 * l = 144 * (2 * l); omega
        have hlo_e : lo (Nat.mod v (Nat.shiftLeft 1 (Nat.mul 288 l))) j = lo v j := by
          unfold lo; rw [hrad]; exact digit_mod 144 v (by omega)
        have hhi_e : hi (Nat.mod v (Nat.shiftLeft 1 (Nat.mul 288 l))) j = hi v j := by
          unfold hi; rw [hrad]; exact digit_mod 144 v (by omega)
        rw [hlo_e, hhi_e]
        exact hv j (by omega)) hR.1
      rw [hl_eq, hsub_eq]
      exact ⟨hL.1, by rw [hL.2, hR.2]; omega⟩
    · simp only [↓reduceIte]
      have hn1 : n = 1 := by have := Nat.le_of_ble_eq_true hle; omega
      subst hn1
      have h0 := hv 0 (by decide)
      have hlo_e : Nat.mod v Rbase = lo v 0 := by simp [lo, digit, Rbase]; rfl
      have hhi_e : Nat.mod (Nat.shiftRight v 144) Rbase = hi v 0 := by simp [hi, digit, Rbase]; rfl
      rw [hlo_e, hhi_e]
      exact ⟨⟨by simpa using h0.1, by simpa using h0.2.1, h0.2.2, hacc⟩, by simp [UNode.len]; omega⟩

structure FastValid (a : ℕ → ℕ) (d : FastData) : Prop where
  small : Exact a d.n d.v
  grid : UGrid a 0 d.u
  ulen : d.u.len = W

def Sound (x : State) : Prop := FastValid (generation x.g) x.dat

set_option maxRecDepth 10000 in
theorem block_ok {x : State} (h : Sound x) (fuel : ℕ) (hf : K ≤ fuel) : Sound (doBlock fuel x) := by
  let g := x.g
  let w := width g x.dat.n
  have hw_pos : 1 ≤ w := by
    unfold w width
    split
    · exact le_rfl
    · rw [nmin_eq, nmax_eq]; omega
  have hw_sm : w ≤ 65536 := by
    unfold w width
    split
    · decide
    · rw [nmin_eq]; exact min_le_left _ _
  by_cases hlt : g + 1 < x.dat.n
  · have hblt : Nat.blt (Nat.add g 1) x.dat.n = true := Nat.blt_eq.mpr hlt
    have hw1 : w = 1 := by unfold w width; simp [hblt]
    have hpack := packTree_ok (generation g) 10 0 W x.dat.u (by decide) (by decide) h.ulen.ge h.grid
    let u0 := (packTree 10 W x.dat.u).1
    have hvalid0 : Valid (generation g) ⟨x.dat.n, x.dat.v, u0⟩ :=
      ⟨h.small, ⟨fun i hi => by simpa using hpack.2.1 i hi⟩⟩
    have hr : Ready (generation g) (g + 1) x.dat.n := by
      by_cases hg : g = 0
      · have he : x.dat.n = K := by
          have := h.small.len
          change x.dat.n = cnt (generation g) K at this
          rw [hg, count_gen] at this
          exact this
        rw [hg, he]
        exact Or.inr ⟨rfl, rfl, by decide⟩
      exact Or.inl (gen_gap g (g + 1) (by omega) (by omega))
    have hn : x.dat.n ≤ K := h.small.len.trans_le (count_le (gen_good _) _)
    obtain ⟨a, ha, ht, _, _⟩ := front_ok fuel ⟨x.dat.n, x.dat.v, u0⟩ (gen_good g) (pass_gen g) hvalid0 hr
      (by show x.dat.n ≤ g + 1 + fuel; omega)
    let y := front fuel (Nat.add g 1) ⟨x.dat.n, x.dat.v, u0⟩
    have hunp := unpackTree_ok a 10 0 W y.u .nil (by decide) (by decide)
      (fun j hj => by simpa using ha.grid.bounds j hj) trivial
    let c : ℕ → ℕ → ℕ := fun j => if j = 0 then a else generation (g + j)
    have h0 : c 0 = a := if_pos rfl
    have hj (j : ℕ) (hj : 0 < j) : c j = generation (g + j) := if_neg (by omega)
    let s := nmax (Nat.add g 1) y.n
    have hs_eq : s = max (g + 1) y.n := nmax_eq _ _
    have H : Batch c s w := by
      constructor
      · intro j
        by_cases h0j : j = 0
        · rw [h0j, h0]; exact ht.1
        rw [hj _ (by omega)]; exact gen_good _
      · exact hw_pos
      · exact hw_sm
      · intro j h1
        have hj0 : j = 0 := by omega
        subst hj0
        rw [hj 1 (by decide), h0, add_zero, hs_eq]
        exact ht
    have hres := H.resultFast (n := y.n) (v := y.v) (u := unpackTree 10 W y.u .nil)
      (by rw [h0]; exact ha.small) (by rw [h0]; exact hunp.1)
      (by simpa [UNode.len] using hunp.2) (by rw [hs_eq]; omega)
    have hdo : doBlock fuel x = ⟨Nat.add g w, y.n, y.v, sweepFast s w y.n (unpackTree 10 W y.u .nil)⟩ := by
      dsimp only [doBlock]
      rw [show Nat.blt (Nat.add x.g 1) x.dat.n = true from hblt]
      simp only [↓reduceIte]
      rfl
    rw [Sound, hdo]
    change FastValid (generation (g + w)) _
    rw [← hj w hw_pos]
    exact ⟨hres.1, hres.2.1, hres.2.2⟩
  · have hblt : Nat.blt (Nat.add g 1) x.dat.n = false := by
      cases hb : Nat.blt (Nat.add g 1) x.dat.n
      · rfl
      · exact (hlt (Nat.blt_eq.mp hb)).elim
    have hg1 : 1 ≤ g := by
      by_contra! hg0
      have hg0' : g = 0 := by omega
      have he : x.dat.n = K := by
        have := h.small.len
        change x.dat.n = cnt (generation g) K at this
        rw [hg0', count_gen] at this; exact this
      have hK : K = 55000 := rfl
      omega
    let s := nmax (Nat.add g 1) x.dat.n
    have hs_eq : s = g + 1 := by
      change nmax (Nat.add g 1) x.dat.n = g + 1
      rw [nmax_eq]
      change max (g + 1) x.dat.n = g + 1
      omega
    let c : ℕ → ℕ → ℕ := fun j => generation (g + j)
    have H : Batch c s w := by
      constructor
      · intro j; exact gen_good _
      · exact hw_pos
      · exact hw_sm
      · intro j _
        rw [hs_eq, show g + 1 + j = g + j + 1 by omega, show c (j + 1) = generation (g + j + 1) by rfl]
        exact ⟨gen_good _, pass_gen _, gen_gap _ _ (by omega) (by omega)⟩
    have hres := H.resultFast h.small h.grid h.ulen (by rw [hs_eq]; omega)
    have hdo : doBlock fuel x = ⟨Nat.add g w, x.dat.n, x.dat.v, sweepFast s w x.dat.n x.dat.u⟩ := by
      dsimp only [doBlock]
      rw [show Nat.blt (Nat.add x.g 1) x.dat.n = false from hblt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [Sound, hdo]
    exact ⟨hres.1, hres.2.1, hres.2.2⟩

theorem it_ok {x : State} (h : Sound x) (b : ℕ) : Sound (it x b) := by
  induction b with
  | zero => exact h
  | succ b ih => exact block_ok ih K le_rfl

theorem buildInitU_ok : ∀ (i : ℕ) (xs : List ℕ), XList (i + 1) xs →
    (∀ x ∈ xs, x < Dbase) →
    UGrid (generation 0) i (buildInitU xs) ∧ (buildInitU xs).len = xs.length := by
  intro i xs
  induction xs generalizing i with
  | nil => intro _ _; exact ⟨trivial, rfl⟩
  | cons x xs ih =>
    intro hxl hdb
    obtain ⟨rfl, hxl'⟩ := hxl
    have h0 := count_gen 0 (X (i + 1))
    have hsub := ih (i + 1) hxl' (fun y hy => hdb y (List.mem_cons_of_mem _ hy))
    refine ⟨⟨by rw [h0]; exact le_rfl, by rw [h0]; exact le_rfl, hdb _ List.mem_cons_self, hsub.1⟩, ?_⟩
    simp [buildInitU, UNode.len, hsub.2]

theorem init_ok : Sound init := by
  have hxs := Xs_ok
  have htail : XList 1 Xs.tail ∧ Xs.tail.length = W := by
    cases hxs_eq : Xs with
    | nil => simp [hxs_eq] at hxs
    | cons x0 xt =>
      rw [hxs_eq] at hxs
      exact ⟨hxs.1.2, by simpa using hxs.2⟩
  have hdb : ∀ y ∈ Xs.tail, y < Dbase := by
    have aux : ∀ (i : ℕ) (l : List ℕ), XList i l → i + l.length ≤ W + 1 → ∀ y ∈ l, y < Dbase := by
      intro i l
      induction l generalizing i with
      | nil => intro _ _ _ hy; cases hy
      | cons a l ih =>
        intro hxl hlen y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · rw [hxl.1]; exact Xlt (by simp at hlen; omega)
        · exact ih (i + 1) hxl.2 (by simp at hlen; omega) y hy
    exact aux 1 Xs.tail htail.1 (by omega)
  have hu := buildInitU_ok 0 Xs.tail htail.1 hdb
  exact ⟨⟨(count_gen 0 K).symm, (first_ok _ Klt).2.2⟩, hu.1, by change (buildInitU Xs.tail).len = W; rw [hu.2, htail.2]⟩

/-! Final score computed in one linear pass over `UNode`. -/
def weight (c d : ℕ) := d*(2*c+d-1)/2
def credit (p x h : ℕ) := p + p*(2*x*h+h*(h-1))/(2*x*x)
def unitScore : ℕ := 10^10
def exactScore (v n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) unitScore (fun j p => credit p (digit 16 v j) j) n

structure Score where
  index : ℕ
  val : ℕ

def scoreWalk : UNode → List ℕ → Score → Score
  | .nil, _, e => e
  | .cons lo _ tl, x :: xs, e =>
    let d := lo - e.index
    scoreWalk tl xs ⟨e.index + d, credit e.val x (weight e.index d)⟩
  | _, [], e => e

def scoreU (y : FastData) : Score :=
  scoreWalk y.u Xs.tail ⟨y.n, exactScore y.v y.n⟩

theorem weight_ok (c d : ℕ) : weight c d = ∑ j ∈ Finset.range d, (c+j) := by
  have aux (k : ℕ) :
      (∑ j ∈ Finset.range k, (c+j))*2 + k = k*(2*c+k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ]; nlinarith
  unfold weight
  rw [Nat.mul_sub, mul_one, ← aux d, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide)]

theorem quadratic (z : ℚ) (hz : 0 ≤ z) (h : ℕ) :
    1 + h*z + (h:ℚ)*(h-1)*z^2/2 ≤ (1+z)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ (1+z) h, Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+z))
    have h0 : (0:ℚ) ≤ (h:ℚ)*(h-1) := by
      cases h
      · simp
      · push_cast
        ring_nf
        positivity
    linarith [mul_nonneg h0 (pow_nonneg hz 3)]

theorem credit_le (p x h : ℕ) (hx : 0 < x) :
    (credit p x h:ℚ) ≤ (p:ℚ) * (1+1/(x:ℚ))^h := by
  have hxp : (0:ℚ) < x := by exact_mod_cast hx
  by_cases h0 : h = 0
  · simp [h0,credit]
  have hu := (floor_box (p*(2*x*h+h*(h-1))) (2*x*x) (by positivity)).1
  simp only [Nat.cast_mul,Nat.cast_add,
    Nat.cast_sub (by omega : 1 ≤ h)] at hu
  push_cast at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (quadratic (1/(x:ℚ)) (by positivity) h)
    (Nat.cast_nonneg _))
  unfold credit
  rw [Nat.cast_add]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < 2*x*x)
  rw [add_mul]
  refine (add_le_add (le_refl _) hu).trans_eq ?_
  field_simp; ring

theorem score_step {B x c d p : ℕ} (hx : x ≤ B) (hp : 0 < x)
    (hd : c+d ≤ countFinal x)
    (h : (p:ℚ) ≤ unitScore * partialProduct B c) :
    (credit p x (weight c d):ℚ) ≤ unitScore * partialProduct B (c+d) := by
  refine (credit_le p x _ hp).trans ?_
  rw [weight_ok]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (bucket_bound hx hd) (by positivity)

theorem final_cnt_mono : Monotone countFinal := by
  intro x y h
  by_contra! hh
  have := (countFinal_spec x _).2 hh
  exact lt_irrefl _ ((countFinal_spec y _).1 (this.trans h))

theorem final_cnt_le (x : ℕ) : countFinal x ≤ x := by
  unfold countFinal
  rw [← count_gen]
  exact count_le (gen_good _) _


theorem exact_score_bound {a : ℕ → ℕ} (ha : Good a) {n v : ℕ}
    (he : Exact a n v) (hc : ∀ z ≤ X W, countFinal z = cnt a z)
    (i : ℕ) (hi : i ≤ n) :
    (exactScore v i:ℚ) ≤ unitScore * partialProduct (X W) i := by
  induction i with
  | zero =>
    change (unitScore:ℚ) ≤ _
    simp [partialProduct]
  | succ j ih =>
    have hv : digit 16 v j = a j := he.vals j hi
    have hl : a j ≤ K := (count_spec ha K _).2 (by rw [← he.len]; exact hi)
    have hx : a j ≤ X W := hl.trans (Xmono (Nat.zero_le W))
    have hcnt : j+1 ≤ countFinal (a j) := by
      rw [hc _ hx]
      exact (count_spec ha (a j) j).1 le_rfl
    have hh := score_step hx ((Nat.succ_pos j).trans_le (ha.lb j)) hcnt (ih (by omega))
    rw [weight_ok, Finset.sum_range_one, add_zero] at hh
    change (credit (exactScore v j) (digit 16 v j) j:ℚ) ≤ _
    rwa [hv]


theorem partial_le_growth {B c : ℕ} (h : c ≤ B) :
    partialProduct B c ≤ growth B B := by
  rw [growth_diag]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  conv_rhs =>
    arg 1
    rw [hd]
  rw [Finset.prod_range_add]
  exact le_mul_of_one_le_right
    (Finset.prod_nonneg (fun _ _ => pow_nonneg (zero_le_one.trans (gain_ge _ _)) _))
    (Finset.one_le_prod (fun _ _ => one_le_pow₀ (gain_ge _ _)))



theorem stable_counts {x : State} (h : Sound x)
    (h1 : x.dat.u.hiAt (W-1) ≤ X 213) (h2 : x.dat.u.hiAt 212 ≤ x.g+1)
    (z : ℕ) (hz : z ≤ X W) : countFinal z = cnt (generation x.g) z := by
  have hh : cnt (generation x.g) (X W) ≤ X 213 := by
    have := h.grid.hiAt_ok (k := W - 1) (by rw [h.ulen]; decide)
    simpa [W] using this.trans h1
  have hk : cnt (generation x.g) (X 213) ≤ x.g + 1 := by
    have := h.grid.hiAt_ok (k := 212) (by rw [h.ulen]; decide)
    simpa using this.trans h2
  have hu : X 213 < generation x.g (x.g+1) := by
    exact lt_of_not_ge (fun he => ((count_spec (gen_good x.g) _ _).1 he).not_ge hk)
  rw [count_gen]
  apply fast_count
  rw [← count_gen]
  exact ((cnt_mono (gen_good x.g) hz).trans hh).trans_lt hu

theorem scoreWalk_ok {a : ℕ → ℕ} (_ha : Good a)
    (hc : ∀ z ≤ X W, countFinal z = cnt a z) :
    ∀ (i : ℕ) (u : UNode) (xs : List ℕ) (e : Score),
    UGrid a i u → XList (i + 1) xs → i + u.len ≤ W → u.len ≤ xs.length →
    e.index ≤ countFinal (X i) →
    (e.val : ℚ) ≤ unitScore * partialProduct (X W) e.index →
    (scoreWalk u xs e).index ≤ countFinal (X (i + u.len)) ∧
    ((scoreWalk u xs e).val : ℚ) ≤ unitScore * partialProduct (X W) (scoreWalk u xs e).index := by
  intro i u
  induction u generalizing i with
  | nil =>
    intro xs e _ _ _ _ he1 he2
    simpa [scoreWalk, UNode.len] using ⟨he1, he2⟩
  | cons lo hi tl ih =>
    intro xs e hu hxs hbound hlen he1 he2
    cases xs with
    | nil => simp [UNode.len] at hlen
    | cons x xs =>
      obtain ⟨rfl, hxs'⟩ := hxs
      obtain ⟨hlo, _, _, htl⟩ := hu
      dsimp only [scoreWalk]
      have hi1 : i + 1 ≤ W := by simp [UNode.len] at hbound; omega
      have ha1 : e.index ≤ countFinal (X (i + 1)) :=
        he1.trans (final_cnt_mono (Xmono (Nat.le_succ i)))
      have hb1 : lo ≤ countFinal (X (i + 1)) := by
        rw [hc _ (Xmono hi1)]; exact hlo
      have hd : e.index + (lo - e.index) ≤ countFinal (X (i + 1)) := by omega
      have hstep := score_step (Xmono hi1) (Xpos _) hd he2
      have hres := ih (i + 1) xs ⟨e.index + (lo - e.index), credit e.val (X (i + 1)) (weight e.index (lo - e.index))⟩
        htl hxs' (by simp [UNode.len] at hbound; omega) (by simp [UNode.len] at hlen; omega) hd hstep
      simpa [UNode.len, Nat.add_assoc, Nat.add_comm 1] using hres

theorem scoreU_bound {x : State} (hx : Sound x)
    (hc : ∀ z ≤ X W, countFinal z = cnt (generation x.g) z) :
    (scoreU x.dat).index ≤ countFinal (X W) ∧
    ((scoreU x.dat).val : ℚ) ≤ unitScore * partialProduct (X W) (scoreU x.dat).index := by
  have hxs := Xs_ok
  have htail : XList 1 Xs.tail ∧ Xs.tail.length = W := by
    cases hxs_eq : Xs with
    | nil => simp [hxs_eq] at hxs
    | cons x0 xt => rw [hxs_eq] at hxs; exact ⟨hxs.1.2, by simpa using hxs.2⟩
  have h0 : countFinal (X 0) = x.dat.n :=
    (hc _ (Xmono (Nat.zero_le W))).trans hx.small.len.symm
  have hres := scoreWalk_ok (gen_good _) hc 0 x.dat.u Xs.tail ⟨x.dat.n, exactScore x.dat.v x.dat.n⟩
    hx.grid htail.1 (by rw [hx.ulen, zero_add]) (by rw [hx.ulen, htail.2]) h0.ge
    (exact_score_bound (gen_good _) hx.small hc _ le_rfl)
  simpa [scoreU, hx.ulen] using hres

theorem conclude {x : State} (h : Sound x)
    (h1 : x.dat.u.hiAt (W-1) ≤ X 213) (h2 : x.dat.u.hiAt 212 ≤ x.g+1)
    (h3 : unitScore * (16 * (X W)^2 + 1) < (scoreU x.dat).val) :
    ¬ (type_of% @main) := by
  have hc := stable_counts h h1 h2
  obtain ⟨hi, hu⟩ := scoreU_bound h hc
  have he := partial_le_growth (hi.trans (final_cnt_le _))
  have hl : (unitScore:ℚ) * (16*(X W:ℚ)^2+1) < (scoreU x.dat).val := by exact_mod_cast h3
  have hp : (0:ℚ) < unitScore := by norm_num [unitScore]
  exact growth_obstruction (X W) (le_trans (by decide : 4 ≤ X 0) (Xmono (Nat.zero_le _)))
    ((lt_of_mul_lt_mul_left (hl.trans_le hu) hp.le).trans_le he)

def check (x y : State) : Bool :=
  Nat.beq x.g y.g && Nat.beq x.dat.n y.dat.n && Nat.beq x.dat.v y.dat.v && UNode.beq x.dat.u y.dat.u

theorem transfer {x y : State} (hx : Sound x) (n : ℕ) (h : check (it x n) y = true) :
    Sound y := by
  have eq {l r : State} (h : check l r = true) : l = r := by
    rcases l with ⟨g, ⟨n, v, u⟩⟩
    rcases r with ⟨g', ⟨n', v', u'⟩⟩
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hg, hn⟩, hv⟩, hu⟩ := h
    rw [Nat.eq_of_beq_eq_true hg, Nat.eq_of_beq_eq_true hn,
        Nat.eq_of_beq_eq_true hv, UNode.beq_eq_true hu]
  rw [← eq h]
  exact it_ok hx n

def pt1 : State := ⟨1, 5500, 0xd6c9d6bdd6a9d6a7d697d67bd677d661d657d653d64fd631d62fd61bd609d603d5f7d5edd5e9d5e1d5dfd5d9d5cdd5c7d5b7d5a3d59fd59bd575d573d56dd563d561d55fd553d549d51dd519d50fd50dd4fdd4fbd4f9d4e7d4e1d4d1d4c3d4b5d4afd4a3d49fd48fd481d47dd467d45fd43bd413d40fd40dd405d3f7d3efd3e1d3d1d3cdd3afd3a7d393d38dd387d383d381d379d35fd359d351d345d343d33dd333d325d319d301d2ffd2f1d2e7d2e3d2d9d2d7d2cbd2c5d2c3d2b1d2afd2a1d299d28dd26bd265d261d257d253d24bd22fd22dd223d21fd21bd217d201d1f3d1f1d1e9d1ddd1cbd1bfd1a3d19fd193d181d179d177d16bd15bd13bd139d133d121d11dd10dd103d0ffd0edd0ebd0dfd0d1d0c5d0a9d0a5d07bd073d05fd055d04fd04dd043d03fd03bd039d023d01dd01bd019d011cfffcffdcfebcfd3cfd1cfc3cfc1cfbfcfb7cfadcf9fcf95cf91cf81cf7dcf6dcf69cf5dcf5bcf4fcf4bcf49cf33cf19cf17cf09cf03ceedced3ced1cebfceb9ceb1ceabcea9ce9bce83ce7dce79ce75ce61ce5bce57ce4bce47ce27ce1fce0fce0bcdfdcdf1cdd5cdcfcdc9cdc3cdb5cdb1cda7cd7dcd67cd55cd37cd21cd17cd07ccf7cce9cce7ccdbcccfccc9ccb1ccabcc99cc8dcc81cc6bcc67cc61cc5dcc5bcc57cc4dcc09cc07cbffcbfdcbefcbe5cbdbcbcfcbbbcbb7cbb1cba7cb9dcb99cb93cb6bcb67cb61cb57cb4dcb41cb3fcb31cb1bcb07caffcae7cadfcac1cab9caafcaabca97ca8fca85ca7bca69ca5fca4fca4bca49ca3fca3bca35ca31ca27ca1fca1dca0bc9f9c9f7c9f5c9f1c9e7c9e5c9d3c9d1c9cfc9cdc9b5c99fc99dc997c98dc979c96dc955c94dc94bc947c945c939c933c929c925c913c905c8f3c8dfc8c5c8bbc8b9c8afc89bc899c897c893c885c87bc879c875c85dc853c84bc82dc82bc823c811c7fdc7d5c7d1c7c9c7c5c7bfc7bbc7b1c7a7c7a3c78dc785c783c77bc759c747c735c72bc717c711c707c6f9c6f7c6f5c6edc6e5c6e3c6d1c6cdc6bbc6a7c6a3c68bc67dc673c655c653c649c63fc631c623c61dc611c60fc60dc609c605c5fbc5f9c5ebc5dbc5cdc5c3c5b5c5b3c5a9c5a5c5a3c587c573c56dc563c54fc53dc53bc533c52bc529c50fc50dc4fbc4edc4ebc4e7c4dbc4d7c4b9c4abc495c493c48dc48bc489c479c469c459c455c447c439c42dc427c419c411c40fc409c3fdc3f3c3f1c3d5c3cdc3c9c3bbc3b9c39bc389c36bc369c361c34dc341c335c32fc32dc325c319c315c311c30bc307c2f9c2f1c2efc2edc2e7c2d9c2cbc2b1c28fc289c281c277c26fc26bc265c24dc249c247c239c21fc217c1f7c1e9c1e5c1e1c1cdc1c5c1c3c1afc1a5c1a3c19bc199c17fc177c159c157c149c12fc125c121c0ffc0ebc0e9c0dfc0d3c0cdc0cbc0abc0a5c097c08bc087c083c073c05fc051c04fc04bc047c041c021c019c013c00dbff7bfedbfe5bfe3bfd7bfd1bfc5bfb9bfafbfa1bf97bf95bf83bf81bf7fbf69bf61bf5fbf59bf57bf4dbf47bf45bf3dbf33bf27bf1dbf19bf11bf07beffbef7bedfbed3bec5beb5beb1beabbe8dbe7fbe73be6bbe67be57be51be3fbe37be15be11be0fbe0dbe0bbe05bdf9bde3bdbfbdbdbdadbd8fbd89bd83bd67bd65bd5dbd57bd39bd2bbd29bd09bd07bcf5bcf3bcedbce9bce3bce1bcd1bcbdbcafbc95bc91bc8fbc89bc71bc5fbc5dbc55bc4bbc49bc45bc37bc21bc1bbc0fbbf1bbefbbe5bbe1bbcbbbbfbba9bba5bb95bb8fbb85bb7dbb73bb5bbb53bb51bb41bb33bb21bb13bb0dbb01baf1bae5baddbad3babdbabbbab5baa1ba91ba8dba89ba7dba65ba63ba51ba37ba2fba27ba1fba0fba0bb9f1b9ebb9e7b9e3b9dfb9d5b9d3b9cfb9cdb9b1b9afb9a1b987b971b96fb96bb969b967b95fb95bb941b92fb92bb925b923b919b901b8e3b8d3b8c9b8bfb8b1b8a9b89db88bb881b87bb879b865b861b85db853b84fb845b83bb831b821b811b801b7efb7e9b7e3b7dfb7d1b7cdb7c1b7bbb7b3b7a3b79db785b76bb763b761b753b74fb727b725b70db709b6ffb6d3b6d1b6cbb6c1b6bfb6bdb6b3b6afb6adb6a1b699b691b679b65bb637b62db627b61fb60bb5ffb5efb5e1b5ddb5d9b5d1b5c7b5bfb5bdb5b3b5a1b591b589b587b581b561b55bb54db541b51fb519b511b509b507b505b4fbb4f3b4e7b4ddb4c9b4c1b4b9b4a3b491b48db47db471b461b45bb44bb449b43fb433b429b425b40fb407b3fdb3f9b3f7b3e5b3e3b3d1b3bfb3a9b39fb389b371b36bb367b365b361b359b347b343b339b327b325b321b31fb31bb30bb301b2fdb2f9b2f7b2edb2cbb2c7b2c3b2bbb2b9b29bb295b287b275b271b243b23fb23bb22fb22db22bb221b217b1fdb1f5b1e9b1e7b1d7b1d5b1adb1a3b19fb187b183b181b177b16fb169b165b15db155b145b141b131b123b10db0ffb0f5b0ddb0d3b0cfb0bbb0b5b0afb0abb09fb09db08db08bb07db079b075b059b04db037b033b029b01db019b00fb00baffdaff7afe9afe7afddafc9afa7afa5af97af8daf85af83af7faf6faf6baf5faf3faf39af37af2daf2baf1baf19af0baf03af01aefbaef9aee3aed5aecfaec7aec5aeb5ae9dae99ae93ae89ae6dae6bae67ae65ae63ae5dae5bae49ae39ae17ae13ae0dadffadf9ade1addfadd7adc7adb7adb3adadada9ada3ad9dad95ad7bad6dad67ad61ad41ad3bad35ad31ad2dad1dad0dad07acfdacfbacf9ace7ace5ace1acd5acd3acc9acc3acbfacb7acb5ac9bac97ac91ac85ac81ac73ac51ac4bac49ac47ac3bac35ac17ac0babf9abf7abdbabd7abd3abc9aba7ab9dab95ab91ab79ab69ab55ab47ab45ab43ab31ab27ab11ab09aaf3aaebaae7aadfaad9aacfaac3aaa5aa93aa85aa79aa67aa5faa5baa3faa33aa25aa1baa0fa9fba9f3a9f1a9e3a9dfa9c9a9c1a9b1a993a98fa97fa97ba979a977a971a95da959a953a939a931a929a925a91fa913a911a909a907a903a8f7a8e1a8dba8d1a8c1a8bda8a7a89fa887a87ba867a859a857a841a83fa835a82fa81ba811a80fa807a7fba7f1a7efa7e5a7dda7bda7b7a7b5a7afa7a5a79fa799a791a781a771a753a749a741a73da73ba729a71fa719a713a709a6fba6efa6e5a6dda6d7a6c7a6c5a6b5a6b3a697a691a681a677a665a659a63ba631a623a613a607a601a5f1a5e3a5e1a5dda5cfa5cda5b9a5afa5a5a5a3a599a593a591a58da55da555a553a551a547a543a541a539a529a521a50fa501a4fba4f9a4e5a4d9a4d1a4cba4bfa4b7a4a7a49da493a48fa47ba46da45ba457a451a44da447a445a43fa433a42fa42ba421a41ba3cfa3cda3c5a3c1a3b3a3afa39ba37ba36da36ba359a355a34ba331a32fa317a305a303a2fda2fba2dda2d5a2cba2bfa2b7a2ada2a1a299a297a28fa285a283a27da279a273a271a25fa25ba24ba245a221a21fa219a215a20fa1f7a1f1a1d7a1b3a1afa1aba1a5a193a165a15fa15ba157a14da143a13ba137a131a129a10fa109a0fda0f5a0f1a0eda0e1a0dfa0d5a0cda0bfa0b1a0ada0a5a097a08da089a07ba079a073a06ba05fa05ba043a041a03da033a023a015a00f9ffd9ff79fef9fe59fdd9fc99fc59fb79fb59fa99f939f8d9f6d9f639f5d9f599f3f9f2f9f1b9f0d9ef79ef39eeb9ee39edf9ecf9ec79ebb9e919e899e7d9e7b9e6d9e639e5d9e499e419e399e319e239e1d9e179e119e0f9e0d9dfd9dfb9de99de19ddd9dd19dc99dbf9db59dab9d9f9d919d8d9d8b9d599d539d4b9d479d419d3f9d359d2d9d2b9d219d179d0f9d0d9d099d019cf59cd79cc99ca99c979c8b9c879c7d9c799c6b9c579c4f9c3d9c339c299c1b9c139c079c019bfb9bf59bf39bdd9bd59bd39bcf9bcb9bc19bb59b9d9b9b9b979b8d9b7f9b6f9b619b539b419b399b359b339b1b9b059af39ae99ae79add9acf9ab79ab59aab9a8b9a859a819a7f9a5b9a539a499a3f9a3b9a399a319a2f9a279a1199ff99fd99f999ed99d199bd99b999b799b399ad999399919989997f9967995f9955994f99379935991b9917991198fd98f998ef98d398c998ad989f989998879885987d987b9869985b984998359823980d980397ff97f997f197eb97e797e597c797bd97b997ab97a7979f97979791976597599751974f974b9747973b9737971b971997159713970b970996f796f596e996e796cf96c396bb96ab969d969b969996939691968d9683967b966f966b9667965796539643963d962f962b9615960d960595f795f395e995d195bd95a995a795a395859583956f956595579545953b95339525950794fd94f994f794ef94eb94d594d194c794af94a994a5949394879481947b9473945d9457944d944994459435942d941b9417940d940793f993f193e793e593d793d593d393cb93c793c393bd93a99399938d93879385937b93699363935b93599327932393219315930f930d930592cd92c992bb92a9929792879283927992759263925b923b9233923192299227921b920791f791ed91e191d991d591b991b59197918f918d9185917b9173916f91699167914b91379133912d91219107910390f790f390f190e590cf90bb90b790ab908f9085908390799071906b90679065904990479025901f9015900b90038ff98ff38fef8fed8feb8fb38fa98f9f8f998f958f878f818f718f678f638f5f8f538f4b8f398f318f2b8f218f178f098f058efd8ef58ee78ed18ecd8ec78eb78ead8eab8ea38e958e918e878e7d8e5d8e4b8e498e458e418e318e218e158e058dff8df18de58dd38dd18dc78dbd8dab8da78d9f8d9d8d8b8d898d7d8d778d6b8d578d558d4d8d338d2f8d298d258d098d018ceb8cd78cd38cc38cb58caf8cab8ca58c7f8c718c698c658c518c4b8c478c3f8c2f8c2d8c238c158c058c018bf38be58bdf8bdd8bcf8bbd8bb58bb18ba98b938b758b6d8b678b658b5d8b538b3f8b338b318b2f8b0d8b078b018aff8afd8aef8adf8acf8ac18abb8aa78aa58a9d8a938a8b8a818a7f8a6d8a618a538a418a3f8a358a278a218a0f8a098a0789fd89f589e789c989c789c189b389a989a1899b89838969895f894f893f893d8935892d8927891d8919890f8905890388f988f588f188ed88e788dd88cd88c588b188af888b887d887988738869886188558851884f884b884588418831881d881b880f87ff87ed87e787cd87c387b987a587a3879b8793878987858783877f876b8767876587498743873f8739872f8725870586f386e986d186cf86c186bd86b186ad86a386998693868b867b866f865d865b8659864f86338625861b8609860185ff85eb85e185cd85c785b185ad85a985a78585857d855f8557854f8549853b852d852b8521851184ef84d784d384c984b984b784ab84a38497848d847b8471846d845d8451844b843d84378431842d840583f783ef83eb83e583e383dd83d783d183bf83b583a1839d838b83878379836f8359834583438341833b833783298327831f8315830b83078305830182ed82eb82e382cf82c982c182bf82bb82b982b782ad82ab82a78283827982718265825f824d82478235822d822b821b820d81fb81f781e381dd81db81cb81c781b781ad81a381a1819d8195818f818b818581838161815b8147813f81398129810b810980f580ed80e580e380e180d780d580b380a3809f8095808f807d807b8077806b8063804380418023801b801780037fff7fdd7fc77fbf7fb57fab7fa17f8f7f877f797f737f6f7f677f5b7f537f4b7f497f3f7f3d7f297f1f7f157efb7ef97ef77edb7ed77ec97eb97ea77ea57e957e837e817e597e557e4d7e477e457e2d7e277e257e237e1b7e0f7e097e077e057e017de37de17ddd7dc97dbf7db77db17da77da57da17d9d7d9b7d977d897d837d7d7d737d5b7d537d477d417d3d7d257d0d7d077cf77ced7ce77cdd7cd37cbd7cbb7ca37c937c897c857c837c777c597c4d7c3d7c297c1d7c1b7c177c137c097c037c017bf57beb7be57bd77bd57bc77bc57bc17bbd7bad7b9d7b997b877b817b7d7b717b6b7b677b577b317b217b177b077b057b037ae17add7ad17acb7ac97abd7aa37a917a717a697a677a637a597a537a517a417a297a217a1d7a177a0f79fb79f979f779dd79d179c979c379a9799f7997798779817979796b7969794f794b793b7927791b791378ff78fb78f578f378f178cb78c378bf78bb78a778a1788f787978697857785378417833782f782978257821781f78177805780177f377f177df77d577c977b777b577ad77a777a3779d7795778f7783776f775d7749774577437733772f7721771b770d770776f376db76d176c776c576bd76a776a376857681767d767b7673764d763f763176217613760375f575f375e575dd75db75d575c975c175bf75b975b375a9759f7595758d7585757d756d7565755f7551754f7545753f7535751d750974fb74ef74ed74e774e174dd74d974cf74c774b574b174a5749b748d747f746d7463745f74597437742f742d741d741b7419740b740573f373eb73df73d973cf73bf7399738773757371736f736773577353734b7347733d7339733773357321731972f772f372e572dd72db72d372cb72c172bd72bb72b572a772a3729f729d72997297728d72657263725772537251724d7243723372217211720171ff71f571ef71d771d571cb71c171bb71af71a57199718f717b717571637153714f7145713f713b7135711d711771117109710570f970ef70e570d770cd70c170b570a1709f7091707d7077706f706d706970517041703f7037701570036fff6ff56ff16fe36fd76fd16fcf6fbb6fa16f9d6f8b6f896f5f6f576f516f436f3d6f336f2d6f296f1f6f1d6f1b6f096eff6ef76ee16edd6ed56ed36eb76eb56ead6ea76e9d6e976e7b6e5d6e5b6e556e436e3f6e376e2b6e296e196e176e156e036df76ddb6dd36dc16dbb6db16dab6d9d6d956d8f6d8d6d896d7b6d6d6d6b6d576d496d396d1d6d136d116d016cfd6cf76cef6cc76cbd6cbb6cb76cb36ca96c9b6c956c896c816c676c616c5d6c556c4f6c4b6c3f6c376c316c2d6c216c176c0f6c0d6c036bf96beb6bdf6bc76bbf6bb76baf6bab6b8f6b7b6b776b696b676b5f6b5b6b476b3d6b376b336b276b176b096b016afb6af76aef6ae56ae16add6acf6ac76a956a876a7d6a776a756a6f6a6b6a576a556a476a3d6a316a2f6a2d6a136a116a096a0769f569e969e769d369cd69c969c569c169bb69b569a16991697f6975696b6969695d695769536951691b6915690d690b690568f968f368ef68e568d968cf68bb68b368ad68ab68a36897688f688d688b686f686d6865685d685968496835683168296817680b67fd67f567ef67e367d967cf67bd67b767af67a767a56793677f6775675d67556753673b6731672d67196717670f670766f566eb66e766e566db66cb66bf66956691668b667b6679666f666d66696655664f663b6633662d662766136605660365e765dd65db65d765d1659d658d65876583656b6569656565596555653d6539652d6523651d651565136509650564f764f364e164dd64cf64cd64c964c5649b64976493649164756473645d645b64536443644164396433641b640d640b640363f963f763e363d563d163a3639d638f638b63836381637b63796377636d634d633b632b6329631b63156313630162db62d962d562cf62cb62c762af62a7629962936289627b6271626162576245623b6235620d6209620361fb61f961f561ef61eb61df61d761d361cb61b361af61a961a36197618f617b616f616d61656159614f614b6149613b6137610d61056103610160f960f760f160ef60d960d360d160c560bf60b160ab60a5608d6079606f606b6059605160476039602960236015600f5ffb5fed5fe35fe15fdf5fd95fb95fb75fb55fad5fab5fa35f8d5f855f835f795f755f715f6f5f535f415f395f2d5f2b5f235f115f055efd5ef95eed5ee35edd5ec55ec15ebf5eb15ea95e955e8d5e755e715e6d5e6b5e575e515e4d5e455e395e335e1d5e135e0b5e035df75def5de35dd75dcf5dc15db35da75d855d775d755d6b5d695d675d5d5d4f5d4b5d495d435d355d2f5d275d255d235d1d5ceb5ce95cdd5cd15cbf5cab5ca35c9b5c8f5c8b5c835c815c775c735c6f5c6d5c635c535c415c3f5c2b5c295c275c215c155c0b5bff5beb5bc75bc55bbf5bbd5bb15baf5bab5ba75ba55ba15b915b6f5b5b5b4d5b435b3b5b315b235b135b075b055af35acf5ac95abf5ab75aaf5aab5a9b5a8d5a855a835a7b5a695a5f5a515a4d5a435a2f5a235a1f5a155a0b5a0159fb59ed59e559df59dd59c759bd59b559b159ab59a959a759995993598f598159755971595b593f5931592f592b591358fd58f958e558d958cf58c758bd58b358af58a958a55893588b5889586d585958555853584d584358355831582f582b5811580757ff57fb57ef57eb57df57c957c757b557a5579b5791577b575d57515745573d572d572b57295721571f571d57195713570156f956ef56ed56db56d356c756c556bb56b956b1568d56795673566b5663564f564756415633562f5627562556235613560b560955fb55f755f155e755e155cb55c555c355bb55af5591558f558d55875573556b5565554955475533552d552955255521551b550354fb54f154ef54ed54e754db54cb54c754bf54a15499548554815477546f545b544f544d543d5427541753f753ed53e953e553d953d753d153c753c153bd53a7539b538b53895377536b5361535d53595357534f5343533f53275325532353175309530352ff52fd52f552ef52eb52e152db52cb529f5283527d527952775267526552595251523d5237522b52275221521f520351ff51fb51ef51dd51d951c751bb51b551b1519f519751895187517d5165515f515b5155514d5137512d510f5107510550f150eb50e950e150df50cd50c350bf50b750af50ab509b5099508f508350695067505f5039502f50255021501f501550014fe34fdd4fdb4fd34fcb4fc94fc14fbb4f9f4f9d4f774f6b4f5d4f594f4f4f4d4f474f434f334f2b4f254f134f074ef94ef74eeb4ee34edf4ec74ec54eb94e9f4e9d4e954e8f4e8b4e7b4e6d4e694e614e4d4e494e414e3b4e354e274e094e034df34de74ddf4dcd4dbf4dbd4db54dad4da94da14d9b4d994d914d8b4d7d4d7b4d774d734d654d634d554d3b4d2d4d294d1f4d1d4d154d054d034cdb4cd14ccd4cc94cc74cc54cbd4cbb4cb54cb34ca54c934c874c814c774c694c654c614c434c294c1b4c0b4c094c074bf34bdd4bd94bd34bc94bc34bb14ba74ba34b9d4b9b4b974b854b834b7f4b7d4b6b4b5f4b574b4b4b474b3d4b394b2b4b254b214b114b074b054b014ae74ae54adf4ad14ab74aab4aa94aa14a9f4a8f4a8b4a894a794a754a634a594a474a434a3d4a1f4a134a0b49f949ef49eb49e549d549c349bd49bb49b349b149a5499b498549714961495949494941493f493b4937491d491949174907490548fd48f548e148df48db48d548c748bd48b548b348a148994891488748814859484f484748454841483d48354831482948234819480f480347f147e347e147c747bd47b547b147af47a5479d4793478d477d4773476947594751474f4745473d473b4729471f4719470f470946f746f146e746e346df46c346bb46b946b546a746a546a3469d469346754661464d463d462d4625461b46174615460345f945e545d545c545a945a3459945974593458f45894577456f4565455d455b4559454d45454533453145174513450344e944e144db44d944d144cd44c744b744a3449d4491447f447b446d44634461445f44554453444544414431442d4423441d4419440d43f943ef43e743e143db43d143c743b943af43ad43a3439f43954381437b4373436d4367434f434b4347433b4335431d431342f942f742e142cf42cd42bb42b1429f4297429542874279426d42634261425b42594257424f4243423d42394231421d4215420f420b41ff41fb41ed41eb41e141d941c541c341b141a14199418f417d416f4155414d413f4137412d412b411f41174115410d410340fd40e940d940d140c540b340a14093408b40814071406d40534049403d403940354029401f40093fff3ffd3ff33fef3fe33fdf3fd53fd13fcf3fcd3fcb3fbb3fa93f9d3f933f893f813f7b3f713f6b3f633f613f533f3f3f353f2d3f213f133f113eff3ef13eef3eeb3edb3ed33ecd3ec93ec33eb93eaf3ea33e993e973e733e6d3e5b3e593e3f3e3b3e353e313e2b3e293e233e193e173e033dfb3df53deb3de13dd93dcf3dbd3db53dab3da93d973d933d8b3d7f3d753d5f3d553d393d333d2f3d1f3d1d3d193d0b3cff3cfd3cf33ce13cd73ccf3ccd3cc13cbb3caf3c9d3c993c893c873c7f3c793c753c613c573c513c473c333c213c1b3c0b3c073bfd3be73be33bdb3bd33bbb3bb33bb13bad3ba93b8d3b7f3b793b6b3b673b613b5d3b513b3f3b353b2b3b1b3b173b073af73adb3acb3ac53ab13aad3aa93a9d3a953a913a893a7f3a7b3a733a693a593a573a553a4b3a493a413a393a1b3a133a0f3a0d3a0939ff39fd39f339f139df39dd39cb39b5399b3997398b398139773967395f39553951394f394b393f393d3929392739193915390d390b390538fb38e738e538e138db38d338d138cf38b938b538b138a738953893387f387938773873386f3865385738553847383b3837381f3815381337f537f137eb37df37d937d537cf37cb37bb378d3785377d377b37753767375737493747373d372f3725371b3711370f370b370736fb36f136ed36c536bb36b336b1368d368936853683367b3677366f366d366b365d36593651364d36393627361d361b3609360335f335eb35d535c735b735b335ad359b3591358b3589357d35773571355d3553354535393537353135273525351d3519350534f534f334e534db34cd34c934c134b734b534a534953491347934773465344f34453441343d343b342b34293413340d340b3409340133fb33f733ef33ed33eb33d933cd33c733c333b133a933a733a5339d339733933391338d33733361335b33573351331b33193315330b330532f532ed32e732d732d532cb32b932b532af3299328d3285326732653261325732513243323932353233322d32113205320331f331ef31e331df31cb31c931bf31b731ad31a131993195318f318931813179315b314f3143313f3139313131293127311b30f730eb30e330e130cf30c730c530b730b3308b308130773073306930673055304f304d304b30393031302d302b30273017301330112fd52fd12fcd2fcb2fc92fbf2fb92fb32fa12f972f952f8f2f8b2f792f712f6d2f692f632f5f2f592f512f4f2f412f332f2d2f212f192f0b2f092f012ef72ef12eef2eeb2edd2ed92ec52ec32ea92e952e8d2e892e812e6d2e552e472e3d2e392e2f2e2d2e292e272e1d2e192e132e092df52de32de12dd52dcd2dc92dc52dc12db12da52d912d8f2d892d872d792d6b2d652d5d2d552d4d2d432d332d2f2d2b2d252d152d0d2d052d012cf72ce92ce32cdd2cd92cd32cd12cbd2cb72cb52cb12ca32c9d2c952c8b2c832c652c5d2c532c3f2c352c2f2c2b2c252c1f2bff2bfd2bf52bef2bd12bc32bc12bb32ba92ba32b9f2b852b732b6b2b612b5d2b532b412b2d2b1d2b112af52af12aef2ae92adf2add2ad12acb2ac32ac12abf2abd2ab32aa12a972a8b2a872a7d2a732a6d2a692a5b2a532a492a452a3f2a292a232a212a0f2a0d29e729e329dd29d729cf29cd29bb29b329a1299d299b299529932991298b298129792973296d29632961294f294d29452941293d292f2927291d2915290528ff28fd28f528e728c528b128ad289d2891287d287b2873286b2869285b284b2847283f283d2829281b2807280327fd27f127ed27df27dd27cf27c527bb27b327a927a1279d27992795278527832779276d276b2763274527432731272f271f271b2711270326e926e126d926c726ad26a926a726a5269b269326892681267f2677266b26672663265f2653264f2641263f26392631262b26272613260f25fb25e725df25d125c925bf25b725ad25ab25a525a325a1258b257d257b2579256d2565255f255b254b2545252b251f251925172505250324ff24fb24e324db24d124cf24c924c7249f24972493248b2487248324812473246524592445243d243b24312423241b2411240f240923ff23e323dd23cd23cb23af23ab23a323992391238f2371236f23652361235d235b2351234b23412337232323192311230b22f922ef22e722e522df22d522c122bf22a9229f229d2297228f228d227b2279226b22592251224d22492247223f22292227221d22152211220b2203220121f921eb21d721cf21cb21bb21b921ad21a721a3219d219121872181217b216d216921552143213f211d211b2117210720ff20ef20eb20e720e120dd20db20d720cb20c920a3209f2097207b2079206f206320592055204f203b2035202d20232021200920051fff1ff91ff51fed1fe51fe31fdd1fdb1fd71fcf1fc31fbd1fbb1fb31f8b1f871f7d1f751f691f611f571f551f4b1f451f411f371f331f2f1f251f131f0f1f0b1f051f011efd1ef31eeb1ee91ecd1ecb1ebf1ebb1eb91eb71ea51e971e851e7f1e791e671e5b1e551e4b1e3d1e391e331e2b1e211e171e0d1e031ded1de91de51de31dd31dc11db71dab1d9f1d951d8b1d891d7f1d771d711d651d591d571d491d431d3b1d351d331d151d131d031d011cf51ce51cdf1ccb1cbb1cb11cad1ca91ca51c9d1c9b1c8b1c771c691c671c631c591c571c531c4d1c451c431c411c3b1c371c351c251c1d1c1b1c071bf51be51bdd1bcb1bc31bb91bb71bb51ba31b9f1b951b811b7d1b771b6d1b651b5d1b531b4b1b491b291b231b1d1b191b171b091af51af11ad91ad71ad11acd1ac31abd1abb1ab51aa91aa51a9d1a971a7f1a651a631a5b1a591a451a431a3b1a1f1a1d1a131a0519f519eb19e919df19dd19cf19cb19c919c119bb19af19a719a519a3197f197b1975197119551953193f19351933192f192919231917190f190518f918f718f318ef18d918d518c918c718c118b518a318a1189f189d18971893188f18831879184f1847183d1839182f18271825182118091807180317ff17e917db17d717d517c517c117b117a3179f179d17951789177f177d177b1775176d176717631759173f173717351727171717091705170316ff16fb16e916e116db16d716d116cd16c316bf16b916b716b516a916a51695168f1687168516731665165f16531651163d1633162d16271617160d160915ff15e315e115db15d915cf15c715c315b515b115a715a11593158d157f156d15611559154f1547154515311523151b15151507150114fd14f514cf14c114b714b114af14a714a514a1149b1499148f1487147b1479147514731471146b145f1451144d143f1433142d141f141b14191415140d140713e713df13d913d513cb13c513bb13ab13a11395138f138d1381137f13751371136f134f133f133b13391331132b1325131b13151307130112fd12f912e312df12d112cf12cd12c312bd12bb12b112af12a512a3129b12991293128712811277125d125912531245123b1225121d12191217120d11fd11f311dd11cd11cb11b511ab11a5119f119b11971191118d11851181117b117911731171116f114f1145113d11331121111f111d1119110110fb10f710f510e310dd10db10d910cd10bf10b310a91093108b1081107f10751073106d106b104b1041103b103910331025101910131011100910010ff70ff10fe90fe10fdf0fd50fd30fbb0fb10faf0f9b0f910f8f0f8d0f890f7b0f6b0f5b0f570f530f510f3f0f390f370f330f2d0f290f230f1f0f170f150f110f0b0f030efd0ee90edd0ed90ecb0ebf0ebb0eb70ead0ea10e950e930e8b0e890e770e750e6f0e630e610e5b0e530e390e2b0e210e1f0e1d0e170e150e0b0e030df70ded0deb0dcf0dc70db90db70daf0d9f0d9d0d910d8f0d810d7b0d770d730d710d690d5f0d490d430d3f0d390d270d230d1b0d190d090cf90cf10cef0ceb0ce10cdd0cd10cc90cc10cb90cb70ca90c9f0c8d0c8b0c830c7b0c790c6d0c690c670c590c530c470c410c310c2d0c190c0f0c0d0c090bff0bfb0bef0bed0beb0bdb0bd90bc70bc30bbb0bb30bab0ba10b9f0b9b0b970b950b910b650b5b0b550b510b410b3d0b3b0b370b2f0b270b1f0b1d0b190b150b010afd0af70af30aeb0ae90ae10ad70acf0ac90abf0ab50ab10aa10a8d0a890a7f0a790a710a670a530a4b0a410a370a330a2f0a250a1f0a170a0d0a050a0109fb09f109dd09db09d109cf09cb09c909bd09b509b109ad099909950993098d098509810979096b0965096109530951094d093f093b0935092b091f0913090b090908fd08f708f508ed08eb08d908d708d108cd08b308b108990895088b087f087d087b0875086d0869085f0857084f0837082d08250819081708130811080707ff07fb07f307f107e907e707dd07d107cb07c707bd07b907af07a90791078f07870785077d0773076f076d0767076507550753074907450737073507330731072d071d070d070b070506f506f106eb06dd06d906c906c706bb06b906b506af06a5069b068706770675066d0669065f065b0657064f064d0643063906310629061d060f060b060705fd05fb05ed05eb05dd05d905d305cb05c905c505b905b105a505a305970591058f0589057d0579056f0561055d05570551054b05470543053d0539052905250511050504fd04f904f104ef04e304db04d304cb04c904c504c104bd04ad04ab04a904a7049904950485047b04750471046d046b0467045704510449043d0439042f042b042704150413041103fd03f903f303e103db03d903d703d503cd03c503c303bb03b703b303b103ad03a3039b0395038f037d03770375036d0361035d0353034f034b03490337032f032d032b0325031b030d030902fb02f502f102eb02e502e102d502d302c902c702b702b302ab02a502a302a102990291028d028b027b027902770271026f025b0255024b02470241023b02350231022b022702210213020f020301f701f501f101e501e301db01d901d301cf01cd01c301bf01bb01af01a901a701a50197018d018b018701830181016f016b016501630151014f014d014501430141013b01370131012d011901130111010f010b010900ff00fb00ed00eb00e900e300d900d700d500d300c900c500b900b700b100af00a1009900970093008f008d00850083007f007b0071006b006900650061005f00570053004b00490041003f00390037002f002d002b00290023001f0019001700150011000d000b0007000500030001, unpackHex 10 W 0x1e0a3cb660c717da5bdba7541cde948eced816ee1814922e1bbe9c56ba6d160afac1647a1aa9df43297c1530a9151b02199fed193627145ecbc87f9d18a05a00637613950ef725c917aabe56bb7712d321fdc36216beb686a5511218b759d88f15dbe2de610b1165848a98d21501e76919ca10b941f309ef14306bc97d5f1013aabd4b7713671b15ca160f747cbefbd712a5a3b546320edb785eb0f411ebb73f0eb80e48607a76e511390a5a354a0dbafa4f4e75108d549f1af50d330d619d1c0fe85079ff310cb0636688e70f49bb0eb54f0c32c82e34e20eb1541d754e0bba098ed5e00e1edde8bc8a0b45f75097520d921d1c34500ad6631a482f0d0ad8b4939c0a6b205ec7dd0c88d9e872090a04044b2b9e0c0bec12037d09a0e5b595e30b93dc99b1de09419d0cb7c00b207ae18d8208e60447f6a90ab198318b96088df6d82fe00a4707a489910839519912bf09e09e160fbd07e7f2c30d64097e3210c9b10799b9ddc4e3091f9bbdad97074e87b3138c08c4b4d3cde907063e42899c086d5888cb5506c0c0b568de08196381e2ff067df353188107c8b3c592ae063dbb760b9e077b28adcbec05ffff8115930730a2dab22505c4a6d5296f06e90425dc81058b99c77ddf06a42f9617c00554c198141c06620953a2fb052008689cf90622769ce11a04ed5933b78605e55dbb7c4e04bc9fc487c605aaa5f9f5e7048dc8aea05c057237999ea10460c1463cca053bfbc8f2c104357798c85d0507dc9a5856040bda65b0b904d5c4fb378703e3d9177dd404a5a0ab6e5603bd63bd304304775c35188303986b03e049044ae4e4aa0a0374e0309c9d042028c158cd0352b51a866303f71685d1ed0331dc25274e03cf9d9938140312483afff003a9ae0867ea02f3ecc84c690385387f7fad02d6bdb5fcda03622e43a82d02baaf64e0250340812d1aa1029fb6a8fdd9032023a163de0285c8c51f680301088ddf85026cdb6684bc02e323626b750254e4a0c41d02c6680c4f4b023ddae9d27f02aacaf157fe0227b51633fa029040eb22ea02126a5550eb0276bf42993d01fdf22df0d3025e3bab983c01ea447ad7830246ac40c40d01d75967834c0230077f85b901c5296d0d04021a4444301f01b3ad4f259d020559c64c1d01a2de19328201f13f9508ef0192b51b861301dded93d18201832be8b47101cb5bf7025701743c5301c101b98340c1a20165e069eb1001a85c3df5fa01581277c6b70197e0035c41014accff7d18018807eab943013e0aba56f60178cd9029d60131c695e362016a2acf8aeb0125fbb1f006015c19c1fdbc011aa55e97d5014e94bb840f010fbf1a63fb01419648b39b010544907ef50135192c81de00fb3196faa20129185e250900f1822d26c1011d8f070a1300e83279f7e801127880df9e00df3eca7ea00107d053b42300d6a3906d8700fd923426d000ce5d60ae1700f3ba01ab3500c668f2040500ea43c4dd0d00bec31bbd0800e12bade5cd00b768d46ed000d86e12f1cd00b05730c0b200d0076eb4a600a98b6241ac00c7f45efd1a00a302b64a4b00c031a35645009cba94e8d100b8bc1bb6ce0096b07fd87400b190c73e0e0090e211837800aaacc2fc5b008b4cfc0e1200a40d48c8900085ef086b68009dafae21110080c6157bc6009791631795007bd01733350091aff147ec00770b15c86e008c08fad9cd0072752cecca00869a398ae7006e0c8b0a4e0081617dc4900069cf708b1d007c5cadb8de0065bc2f269c007789c489c60061d12936330072e6d17820005e0cd1107f006e71f71ab3005a6da86aee006a296a9dd10056f23fc1ad00660b73099400539935c537006216688fca00506136cd75005e48b3e10b004d48fc52b7005aa0cd87d0004a4f4c6b9000571d3d4ac5004772f950410053bc9994650044b2e0e1fa00507d86e16400420dec37d4004d5eb7343a003f830f2fc1004a5ee98e46003d114803c400477ce96e1b003ab79ee3380044b78e534e00387525909b00420dbb4644003648f7024a003f7e5e65de0034323707f5003d0870781000323011f24e003aaaf480df003041bc3fba003864f75aae002e66724a400036358f55f4002c9d77fb1c00341bdbd9a1002ae6187eb20032170508c300293fa5fd350030263b6bf30027a97955c0002e48b79d6b002622f1db92002c7db9f81d0024ab7515e4002ac48a4b3c0023426e836200291c778f720021e74f5e72002784d79f6f0020998e646e0025fd06f3d7001f58a79fa70024846860ba001e241c326500231a64d68d001cfb7224d30021be6b2544001bde34347200206fefc1ee001acbf1a59e001f2e6c8dd60019c43e1646001df960a1660018c6b153b3001cd05017a20017d2e7309e001bb2c3dc290016e87f5d62001aa0497bc10016071d421a00199872f59600152e67d95200189ad68f9c00145e098d530017a70eab4f001395b0159d0016bcb99d4a0012d50c56a00015db7985b000121bd24215001502f42a9d001169b8b903001432d2d34e0010be796e6b00136ac225c1001019d0cbd10012aa72051c000f7b7dd6300011f19570e7000ee34213e700113fe2670c000e50e174da00109511c4d1000dc422395d000ff0df2b36000d3cccdc5b000f5308e301000cbaabfcc4000ebb4fc26c000c3d8c488b000e297713c0000bc53c686d000d9d447cca000b518cec03000d167fe78c000ae2503762000c94f36b6d000a775a70c6000c186b37fd000a10816f3a000ba0b57fb30009ad9ca9df000b2da2640d00094e8527f7000abf03e27d0008f3157171000a54adc19500089b297fda0009ee757f470008469eb02c00098c3240770007f553b58200092dbcbfb10007a7288b480008d2ef3dba00075bfe68d900087ba572a2000713b7b579000827bc7e9d0006ce37fbfb0007d712dcc400068b63e06000078988551d00064b21147700073efdefaa00060d564d760006f755e7e10005d1eb39e40006b273a156000598c8787f0006703b9b9c000561d78e5300063093676200052d02de390005f3619bfa0004fa35a03b0005b88dcd390004c95bd95b00058000813600049a625372000549a3274500046d3695f7000515600ee9000441c6de6a0004e3225ece0004180219440004b2d60d0d0003efd7dbc200048467d6110003c9385c55000457c5362a0003a4146dad00042cdc612d0003805d77d40004039c3b7500035e0572880003dbf4535800033cfedff50003b5d4dab200031d3cc7710003912e9fe20002feb2afdb00036df307e80002e1549b0100034c14093d0002c517012800032b8425560002a9eecbe400030c3663a500028fd152380002ee1e4c53000276b4541f0002d12fe33700025e8df6770002b55fa2ff00024754bf4c00029aa27901000230ff9230000280edc00000021b85ac1e000268373ca1000206dea0b80002507518f60001f30256590002399de06e0001dfe90314000223a87ca50001cd8b2a0100020e8c30fe0001bbe197a10001fa4097c70001aae55fac0001e6bd9e5c00019a8fd9b40001d3fb825a00018ada9f070001c1f2ce2500017bbf87ee0001b09c564100016d38a98400019ff1363800015f4052d400018feacda2000151d10ad700018082be7f000144e58efc000171b2e90d00013878cfb9000163756af600012c85eff8000155c49bba0001210842110001489b0b45000115fb46a100013bf37f3f00010b5aaa6300012fc8f1330001012244cb000124168c3d0000f74e15f9000118d7abf40000edda45eb00010e07d91a0000e4c321a6000103a2c9390000dc051b1e0000f9a45c5e0000d39cc7470000f0089b420000cb86dc810000e6cbb5f10000c3c0317f0000ddea02760000bc45bc350000d55ffaca0000b51490420000cd2a3c0d0000ae29de360000c54584d00000a782f2440000bdaeb41f0000a11d33290000b662c75900009af620e00000af5eda760000950b54960000a8a025b200008f5a7e960000a223fcce000089e1661500009be7cdff0000849de818000095e9210100007f8df6ac0000902595d500007aaf97ed00008a9ae45300007600e59500008546daa8000071800bf0000080275cca00006d2b493300007b3a636400006900eccf0000767dfbc4000064ff5737000071f045b100006124f81c00006d8f740700005d704f1a00006959cb8f000059dfea730000654da1ce00005672665b000061695d0d000053266cfb00005dab734300004ffab56b00005a1269bc00004cee037c0000569cd432000049ff26f90000534954e20000472cfb90000050169aea0000447667be00004d03633a000041da5d9300004a0e766d00003f57d89c00004736a99800003cedded40000447add4900003a9b7fc1000041d9fd3d0000385fd43300003f52ff8c00003639fd8d00003ce4e4fb00003429262600003a8eb8040000322c80420000384f8c5a0000304345df000036267f4e00002e6cb92100003412b66d00002ca822d400003213600b00002af4d32300003027b2870000295220f400002e4eebd4000027bf697200002c8851bd0000263c105500002ad330d0000024c77ef40000292edce40000236124bd0000279ab03b000022087688000026160be4000020bceebc000024a0564900001f7e0c3600002338fc6c00001e4b536c000021df70e600001d244d6b000020932b6500001c08878c00001f53a95d00001af7940700001e206ccc000019f108aa00001cf8fce6000018f47fd700001bdce54f00001801977500001acbb65e00001717f18d000019c5048e00001637338d000018c868920000155f064c000017d57eff0000148f15f8000016ebe868000013c712230000160b490c00001306ad5400001533487f0000124d9ced0000146391db0000119b99540000139bd38a000010f05d94000012dbbf210000104ba76e00001223093700000fad374400001171694600000f14cfa8000010c6994700000e8235a000001022568300000df5309700000f84607e00000d6d8a0300000eec78f600000ceb0d2600000e5a647400000c6d87cb00000dcde9d200000bf4c9a000000d46d1b200000b80a3a700000cc4e75f00000b10e93300000c47f78d00000aa56ed800000bcfd19d00000a3e0b6d00000b5c464f000009da96d500000aed28750000097aeaba00000a824c6d0000091ee22d00000a1b8872000008c6599f000009b8b42e000008712edb00000959a8d70000081f4127000008fe4171000007d070d5000008a65a1a000007849f8000000851d06f0000073bb00f000008008365000006f58644000007b25321000006b2070500000767210200000671185d0000071ecfa900000632a133000006d9430c000005f689cb000006965f95000005bcba9b000006560b66000005851db0000006182d460000054f9d63000005dcad0f0000051c2545000005a37384000004eaa1790000056c6a55000004bafeef000005377be90000048d2b5100000504939c000004611501000004d39dbf00000436ab3b000004a486f20000040ddd7c000004773d08000003e69c320000044bae3e000003c0d82300000421c9a10000039c82fe000003f97edd000003798eaf000003d2be4e00000357edca000003ad78c1000003379360000003899fc200000318731b000003672542000002fa80f800000345fbd2000002ddb1680000032616aa000002c1f98e00000307694b000002a74ea3000002e9e7c40000028da674000002cd86b200000274f74a000002b23ac20000025d377200000297f9b4000002465e130000027eb90d000002306237000002666f370000021b3b9d0000024f12a600000206e21c000002389a18000001f34dcc00000222fd07000001e0775a0000020e330b000001ce577a000001fa33ef000001bce73c000001e6f815000001ac2006000001d478040000019bfb62000001c2ac7e0000018c7324000001b18e920000017d8144000001a117ca0000016f204a00000191418c000001614a7e0000018205c700000153faa7000001735e7b000001472bf600000165462b0000013ad90300000157b74f0000012efd570000014aaccb0000012394830000013e2163000001189a140000013210210000010e09db00000126747d00000103dfd10000011b4a15000000fa181b000001108c70000000f0aefa000001063763000000e7a0e1000000fc4705000000deea55000000f2b778000000d687fd000000e98503000000ce76c9000000e0ac14000000c6b370000000d8298d000000bf3b5d000000cff97d000000b80b2b000000c8193f000000b12086000000c085c7000000aa78ca000000b93bdd000000a41131000000b238d30000009de76c000000ab7a3400000097f959000000a4fcff0000009244600000009ebf1a0000008cc6af00000098bdc7000000877de300000092f70700000082683a0000008d683a0000007d8353000000880f8d00000078cdce00000082eadd0000007445d50000007df8200000006fe96e00000079357e0000006bb73200000074a13d00000067ad9400000070395200000063ca9d0000006bfc42000000600d5400000067e8270000005c73f100000063fbae00000058fd6000000060355600000055a81a0000005c93920000005273050000005914ed0000004f5ca200000055b85b0000004c643a000000527c6000000049885e0000004f5fbc00000046c8140000004c6157000000442250000000497ff20000004195d400000046ba620000003f2206000000440fd90000003cc5de000000417f1a0000003a80470000003f07220000003850a40000003ca72000000036361f0000003a5e32000000342f9d000000382b52000000323c96000000360da8000000305c6c0000003404b70000002e8e90000000320f700000002cd1a6000000302cf60000002b25610000002e5cc80000002989690000002c9e2600000027fcf60000002af063000000267f31000000295301000000250fc600000027c51100000023ae050000002646420000002259ce00000024d5cd00000021124c00000023736f0000001fd72e000000221e5f0000001ea78500000020d5b50000001d835f0000001f99db0000001c69fb0000001e69dd0000001b5b500000001d45690000001a56f70000001c2bf8000000195c6d0000001b1d31000000186b440000001a18980000001782b4000000191df200000016a2fd000000182cbe00000015cbb900000017448700000014fc780000001665090000001434f7000000158e1d00000013752000000014bf0c00000012bc4b00000013f7e1000000120a8c000000133835000000115f7b000000127fd300000010bada00000011ce6f000000101c020000001123c30000000f830e000000107f7c0000000eefda0000000fe15e0000000e622f0000000f493b0000000dd9d40000000eb6c40000000d568e0000000e29cd0000000cd8360000000da21b0000000c5ea00000000d1f830000000be99a0000000ca1f40000000b79180000000c291d0000000b0cd80000000bb4960000000aa46e0000000b449f0000000a40160000000ad8c500000009df6f0000000a70d200000009824b0000000a0d070000000928df00000009acc400000008d2a900000009504d000000087f9e00000008f715000000082f1300000008a17000000007e1c0000000084ec500000007973000000007ff5d000000074f7f00000007b2cd000000070a6300000007692a00000006c7e300000007223b0000000687df00000006ddd6000000064a20000000069c66000000060f10000000065d0900000005d5d300000006201f000000059ed000000005e5a8000000056a0400000005ad3b0000000537120000000576ac0000000505c500000005428f00000004d6bc00000005106100000004a96f00000004dfd9000000047d8b00000004b0e7000000045322000000048436000000042ac100000004591c0000000403d3000000042f6e00000003de3000000004072c00000003b9d000000003e09b0000000396f100000003bb9d00000003758200000003980300000003555800000003757f00000003361f00000003543700000003180c00000003341f00000002fb0300000003159800000002df7000000002f83100000002c4e200000002dc0300000002a8ee00000002c09c00000002904100000002a616000000027854000000028c7900000002613c0000000273b4000000024ae4000000025c610000000235e80000000245e90000000221a800000002302e000000020e17000000021b3000000001fb330000000206f300000001e8f700000001f36c00000001d75c00000001e08800000001c64b00000001ce4000000001b5d100000001bca100000001a5ec00000001ab8d00000001967b000000019b9600000001881b000000018c5a000000017a64000000017d98000000016d17000000016f510000000160420000000161950000000153e30000000154500000000147ed000000014780000000013c5d000000013b16000000013127000000012f16000000012650000000012386000000011bea0000000118500000000111c8000000010d7b0000000107fd00000001031200000000fe9600000000f90000000000f57a00000000ef3800000000ec9e00000000e5da00000000e42b00000000dca200000000dbcb00000000d41a00000000d41a00000000cc5700000000cc5700000000c4eb00000000c4eb00000000bda300000000bda300000000b6b900000000b6b900000000b00600000000b00600000000a9a000000000a9a000000000a36400000000a364000000009d66000000009d660000000097a70000000097a700000000921f00000000921f000000008cca000000008cca0000000087aa0000000087aa0000000082b20000000082b2000000007def000000007def0000000079520000000079520000000074e00000000074e00000000070ab0000000070ab000000006c88000000006c8800000000689a00000000689a0000000064cc0000000064cc00000000611a00000000611a000000005d8b000000005d8b000000005a28000000005a280000000056e60000000056e60000000053bd0000000053bd0000000050b80000000050b8000000004dc4000000004dc4000000004af3000000004af300000000483900000000483900000000459800000000459800000000430e00000000430e0000000040a60000000040a6000000003e4d000000003e4d000000003c0d000000003c0d0000000039dc0000000039dc0000000037ca0000000037ca0000000035c50000000035c50000000033cc0000000033cc0000000031ec0000000031ec00000000301d00000000301d000000002e68000000002e68000000002cb6000000002cb6000000002b16000000002b1600000000298c00000000298c00000000280b00000000280b00000000269b00000000269b00000000253b00000000253b0000000023dc0000000023dc000000002292000000002292000000002154000000002154000000002024000000002024000000001eff000000001eff000000001de5000000001de5000000001cc8000000001cc8000000001bc1000000001bc1000000001ac3000000001ac30000000019cc0000000019cc0000000018e00000000018e00000000017ff0000000017ff00000000171d00000000171d00000000164e00000000164e .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify1 : check (it init 1) pt1 = true := by decide +kernel
theorem sound1 : Sound pt1 := transfer init_ok 1 verify1

def pt4 : State := ⟨4, 790, 0xd631d59bd575d553d4e7d467d413d3efd3afd319d299d179d177d0ebd05fd03fd039d01dcf17ceb1ceabce5bce47ce0bcd21ccb1cbfdcbdbcbbbcaffcab9ca8fca85ca49ca31c99dc8b9c893c823c7d5c7bfc747c72bc6f7c6f5c63fc623c61dc60fc5a5c587c563c4abc489c3f3c3f1c36bc307c1e1c19bc0abc08bc073c04fc013c00dbfafbf47bf45bf1dbf07beb1be11bce9bc89bc49bc0fbbe1bba5bb85bb33bae5bab5baa1ba89b9b1b95bb901b8bfb88bb84fb821b6c1b6a1b60bb5ffb5d1b5c7b4fbb4a3b44bb433b3fdb3a9b365b2f9b287b243b1a3b181b131b0ddb08baf7faee3ae89adadad7bad61ad41ace5acd3ac81ac47abf7ab91aaebaae7a9c9a9c1a97fa977a903a80fa7f1a7e5a73da6d7a6c5a681a659a631a5cda599a553a541a4bfa39ba36da359a331a2d5a2bfa283a279a1b3a1afa157a043a0339fc99f3f9f1b9e6d9e499de19dd19db59d9f9d0d9c6b9c339c019b979b8d9acf9a1199f999ed99b398fd987d985b983597f197ab9751974f9747962b958394af94a5944d9435941b93d393c39387930f9287927991979133912190f390ab90658f718f398ed18eb78ea38e5d8da78d778d6b8c718c018bdd8b338b2f8a538a218a0789c1893f891d890388f9884b880f87a5877f86e986bd869385c785a9858585578471843d842d83d783d183a183458337830b8265825f821b81c781a1818380e58095807b801b7f877f3f7f297ec97eb97e837e1b7e0f7da17d417c177beb7be57ae17ad17a917a677a637a2979fb79d1799f78ff78bf78697853782f77d5774976d1764d761375b3759f742d73cf73bf73717353733572f372c171cb713b70e570cd70b5706d706970376fbb6f8b6f336f2d6f1f6ed56d6d6d6b6d496c956c4f6c376c2d6c0d6b376b336a776a2f695768f968e5688b685d67f567ef673b6717670f66e56605658d6539652d64e164916473644363e363a36381632b6299626161f961a96197618f6149610560f1608d606f606b600f5fdf5fb55fab5f395e4d5e335e0b5d855d2f5ce95cd15cab5c6d5c295bc75b3b5abf5aab5a8d5a8559ed59bd599358a9586d584357455721571d56ef562f55f155bb55335525551b54cb5481544f539b535d534f533f52cb52795237522b519f517d515550df50694fc14f9f4ef74eeb4ec74ec54eb94e7b4e094ddf4d9b4d7b4d154cc74cb54c874c654c094b9b4b2b4b254b054ab749f948fd48c748914859480347e147af4751474f46f146b946614577453344cd4491447b4461444143e743d143a3439f4395425b4259421d420f414d411740c540393ffd3f9d3f933f6b3f2d3eff3e2b3e173de13d753d553d393d1d3cff3c573c0b3be73bdb3b5d3ac53aad3a0d39ff3981394f390b39053895385737f5378d3767370b36b13685366b35f335913539353735193495344f343d343b342b340933ef3393331b330b32433179314f3127311b30f730e130c7308b30812fd12fbf2f792f6d2f412f192ec52e472e3d2e292de12d8f2d4d2d2f2ce32c5d2c532bff2bef2b852b112abf2a8b2a2329e72995296d29632961291528b1283f282927fd27ed27bb27a92799270326a726a52693257b251f250524db24c923cd23ab238f22d522a9229f22492247222721ad218720ff20dd20c920a3207b20351fbd1fb31f8b1f751f251f051ecb1ea51e4b1ded1de51cf51ce51ccb1c9d1c9b1c691bb71ba31ab51aa91a7f1a1f1a131a0519eb19dd19a719531933190518d918d5189f189317db17d7179d1789176316d71685163d162d161715931559150714fd14c114b114a51499148f1473142d141913a11371136f12cd1287125311ab1185117b114f1133111910e31093108110390fe90fbb0f8f0f6b0f570f110efd0e8b0e770e1d0e030df70d9f0d7b0d5f0d270d090cdd0cb90ca90bff0bab0b9f0b5b0b510b190af70ae10ab10a4b0a410a370a1709c9099909850953093f08cd08990895086d081307e707dd07bd07a9077d0733072d070506f506dd06d90677065b05dd05c90597057d055d055104e304d304c504ab04a90499046b0457041303fd03e103db03b3037d036d034902f502f102b702ab02a302790277023b01f701f101db01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af00990083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x1e2ef5d9dda015c606b5afc01d057c092d7014f1d669fb301be77aae7e301425bd7481a01ad4804e932013616ca9a52019cc3bd962b012a3c353657018ce0b80a26011ee29740b0017d9a7bd8b60113f7be1b1e016eeafb65740109776fb7610160cc64fcc200ff5d9a639b01533909c56100f5a654895801462bb48b4a00ec4dce20c301399f1fd1df00e33a7f1627012d8e5cc94800da8fc9c80c0121f4a00e2300d23f88977d0116cd5131e500ca40600209010c1406790300c28f37522f0101c480df7d00bb290fd32600f7daab891600b40b16b2cf00ee52982f3800ad3285c0a300e52884823100a69cb60baa00dc58cd92c700a0471d829600d3dff83c85009a2f47f48b00cbbaaabd2d009452da325f00c3e5abf676008eaf90187900bc5e2b6bca0089433bae4700b520998e1d00840bc44ac500ae2a6667c4007f0725c62400a77c589862007a2dc20ad000a10c95d8970075894b858f009adc4232fe00711212d11a0094e8eb80b5006cc65c7ee0008f3037c9800068a48380b00089afe405030064aaed69ff008465c453930060d555abe3007f504dbe4b005d27d298ad007a6c558a7300599e23257c0075b890362e005636e993e40071331d09720052f0d5bf26006cda3323b6004fcaa4305c0068ac1a5823004cc31ddc1d0064a72c42250049d19a67a90060c9d278110047043a0b2f005d1287136a0044521e9e4400597fd288ee0041ba45eba50056104bfb34003f3bac74880052c297f7a5003cd55b9476004f9569b630003a8664d7d8004c8780422d00384de7e1b6004997a728e600362b07c13a0046c4b62f3700341cf1b37800440dab3c950032206d187c0041713cc77c003039a9ad8f003eee800a01002e656674f0003c8477be4d002ca19f5314003a323061d8002af05265820037f6bfd6ba00294f7c95b20035d14496f60027be7d6cdd0033c0e6fac700263cbaa0d90031c4d6a0d90024c99fa01d002fdc480d9f0023649da9a7002e06808b8c00220d2acaf8002c42c5ab450020c2c420e1002a9180771d001f84e9f13d0028efc28bcd001e5321fea400275e10173e001d2cf6b4ef0025dbcaf96d001c11f6cbc70024685b6212001b01b5daa50023032f2a920019fbcb00c20021abb9e0300018fd29a9c9002061743ba000180ad99537001f23dcbab4001721bc20e2001df276675a00164177aabc001cccc9381f0015689f9902001bb261c37600149876a78f001aa2d111a40013d0d52b0200199db69aab001310c6d7820018a296c32400125801691a0017b119cf730011a63f19b60016c8e0ce870010fb3b1cab0015e990bebe001056b3ca5a001512d1e220000fb86a09650014444fdddd000f202122b700137db9bcf8000e8d9eaf460012bec187dc000e00aa80b10012071a88aa000d790e8c6f0011568006d1000cf696d68a0010acab34eb000c79115878001009597766000c004db513000f6c5cd447000b8c1e4362000ed552a55c000b1c562c48000e4412bf39000ab0ca9d8a000db8643444000a49525c90000d32102c180009e574e00b000cb0e206490009853038a1000c34a75a8f00092911acf7000bbd2f57bf0008cf7530b9000b4a8ad4f600087a389b7c000adc0ae4eb000828369284000a71c6ba090007d94fb6e2000a0b98e4e100078d65d5e40009a950ca060007445be96600094acc64fc0006fe158e220008efe6b90c0006ba78da780008987c35b30006796b41ba0008446aa82600063ad451a50007f3912e780005fe9beb3b0007a5d02a610005c4ab09b900075b090eaa00058ceb801c0007131e3b9000055748193d0006cdf4b3de000523ac4d7d00068b70cbaf0004f204688300064b78a0d60004c214c65400060df31e880004941df4750005d2c84d88000467e42e66000599e7ad4300043d1adc4f0005632d62f50004142b8de200052e8b15470003ecc88e700004fbec381d0003c6e2da650004cb3d08d60003a26bfbb100049c6a879200037f560c5d00046f626efe00035d93ad0f00044415097a00033d17fe4500041a6d9ae600031d7939b60003f25de1380002ff699ee20003cbd63d050002e27cd9570003a6c7a8c90002c6a7e50300038323b2370002abe02877000360dc68480002921b6cbe00033ff722850002794fabe300032040de4400026173f871000301c0de9e00024a6a77c50002e46ae6cd0002345422770002c8341b1d00021f1359180002ad113b2c00020aa002c4000292f7b6670001f6d559be000279dd5e110001e3e6e76e000261b876c50001d1af6a1a00024a7f98300001c027f67d0002342c6dc70001af49d80a00021eb0ba0a00019f0ebb1e00020a06fd4400018f706adc0001f6272d6b00018068f8ec0001e3099256000171f2b0290001d0a78c320001640813450001bef84437000156a3d9cd0001adf5c0ce000149c0eee200019d99665300013d5a6c4900018ddcd8460001313afa5200017eb9fa0a000125c11ae90001702aeb2500011ab5ff8700016229fba7000110157b8b000154b1cbfb000105db858d000147bcfbc00000fc043d7200013b46bfcb0000f28bcea900012f4a26d10000e960c1bb000123c286750000e09c34bd000118ab6ce90000d82c39bc00010e008afe0000d00d9f43000103c3a4de0000c83d52630000f9e4ad180000c0b85dae0000f06600f70000b97be8ee0000e74515fe0000b28533a70000de7c0b5e0000abd1a33c0000d608ae470000a55eaab90000cde8169700009f29d89f0000c6165cff0000992afca30000be90df220000936bbc680000b754b3e500008de3da9b0000b05f0ecd0000889141c10000a9ad3dc000008371ee9a0000a33ca67b00007e83f18500009d0ad33c000079b5b894000097155b810000751e120300009159e1ed000070ba000c00008bd64d4700006c8034af0000868869e50000686f178f0000816e322900006485200200007c85ab3d000060c0d0c4000077ccefbf00005d20be65000073422d27000059a395fe00006ee3a29200005647ff3900006aaf9ff80000530cb63a000066a486c900004fed4fc9000062c0c7a100004cef233a00005f0386fe00004a0dbd1100005b6a0022000047480c5f000057f37f0b0000449d037a000054a09e6c0000420ba1380000516c1ea900003f92eeab00004e56cb3a00003d31fd5d00004b5f6fca00003ae7e88300004884ef85000038b014a9000045c62dd4000036914d2c00004322142500003486e49e00004097acea00003290165b00003e25f7a2000030a5895500003bcc03b100002ed3fc5000003988e95300002d13e5fe0000375bc9e000002b62cd6000003543cf18000029c3c061000033402aff0000283445d3000031501778000026b3c2e300002f72d5de00002541adc700002da7aea5000023dd77e300002bee0587000022869bec00002a453e4b0000213c98f5000028ac5ae800001ffef45500002722f81000001ecd36ac000025a87f6800001da6ed070000243c5e2200001c89af7a000022de0b1200001b7919730000218cfed800001a72b8ca00002048b479000019762b3100001f10b61800001883125f00001de489f5000017980a2100001cc46522000016b6d5cb00001bae8049000015de0fc600001aa321770000150d664b000019a1e22400001441a539000018aa60700000138067fe000017bc3d7a000012c6649c000016d71e12000012135739000015fab52a00001166fbff0000152698a4000010c111730000145a82b7000010215c5700001396259800000f879f40000012d94e6200000ef28c010000122382b300000e641fdb00001174967b00000ddb0637000010cc481000000d566f120000102a566300000cd7684e00000f8e820d00000c5d203200000ef8930000000be7699000000e684ee500000b76181800000ddd7e6600000b0901bd00000d57ecbf00000a9ffe2300000cd766d500000a3ae60c00000c5bbbe6000009d993c600000be4bcab0000097be35300000b723bd600000921b1fb00000b041348000008c98a1900000a9a4be900000875ff0000000a3443f8000008259165000009d215d9000007d78add000009739c350000078ca7dd00000918bf2f00000744ecc7000008c14361000006ffde600000086d145f000006bd63080000081c125c0000067d6202000007ce1e780000063fc35d0000078319f500000604709e0000073aea73000005cb5349000006f5739c0000059456bb000006b29af60000055f664a00000672472e0000052c6e8f000006346000000004fb5c82000005f8cdf2000004cc1ddc000005bf7cef0000049ea19b0000058851d100000472d697000005533a8e000004481d660000052022eb0000041f8992000004eef7b3000003f7d6e8000004bfa65a000003d23f2a000004921cdf000003ae0d30000004664fd70000038b337b0000043c3b8a00000369a5c700000413a36c00000349574f000003ec91970000032a3c40000003c6f8730000030c48e4000003a2c943000002ef72780000037ff630000002d3ae550000035e7277000002b8f20d0000033e31190000029f33fd0000031f279a00000286480a0000030147100000026e6b2c000002e485d3000002573ed6000002c8d9240000024120c0000002ae36790000022bd4c00000029493ce0000021752ce0000027be77400000203939600000264284a000001f0901d0000024d4d46000001ddf0c00000023750ca000001cc5233000002222413000001bb5a7b0000020dc2e2000001ab040a000001fa258e0000019b4886000001e744680000018c223e000001d518a20000017d762c000001c39b290000016f6a54000001b2d00b00000161e3d2000001a29b5800000154bf6400000193021300000148357c00000183fe5c0000013c225b000001758a8f0000013081b400000167a15f000001254f0d0000015a3d8c0000011a86550000014d5a050000011023e800000140f1ff0000010623b60000013500eb000000fc821a0000012983b7000000f33bad0000011e72cd000000ea15bd00000113cbdb000000e17d41000001098b14000000d935f0000000ffac5f000000d13d22000000f62c82000000c98fae000000ed0729000000c218c2000000e4392b000000bafa50000000dbbf8a000000b41f10000000d396c1000000ad84c9000000cbbc38000000a728ba000000c42cac000000a108ae000000bce97f0000009b2299000000b5e788000000957428000000af288c0000008ff249000000a8a9ff0000008aad57000000a26946000000859a1f0000009c654700000080b6c00000009699cf0000007c017e0000009105b50000007778700000008ba70f00000072f99d000000867b510000006ec5b50000008181090000006ab94e0000007cb61400000066d3070000007818e000000063118d00000073a79f0000005f73730000006f60e20000005bf15d0000006b42ac00000058965b000000674bc1000000555aed000000637aaf000000523dc80000005fcdd00000004f3e0c0000005c44140000004c5a7f00000058dbf300000049921b0000005596b100000046e3e9000000526e0f0000004447b00000004f636d00000041cb1e0000004c75c70000003f65d900000049a3f50000003d16ff00000046ecfe0000003ad251000000444fcd00000038aaa200000041cb6e000000369af90000003f5ef3000000349ec60000003d097f00000032b5070000003aca5d00000030dd5500000038a0570000002f16f7000000368ae80000002d61430000003489570000002bbb8e000000329adb0000002a20b200000030beb80000002899630000002ef4240000002720640000002d3a6400000025b2850000002b913300000024549100000029f7a300000023038a000000286e0c00000021bed500000026f22a0000002085df00000025844c0000001f587d00000024241f0000001e2f9b00000022d0ca0000001d17ff000000218a080000001c0a8e000000204f6c0000001b06fe0000001f20680000001a09e20000001dfc750000001918fc0000001ce3a3000000182f070000001bd4de000000174f820000001ad01f00000016781900000019d50000000015a89300000018e34800000014e08900000017fa60000000141fdf0000001719fb0000001366210000001641ec00000012b3320000001571c400000012069300000014a95200000011605100000013e8ad00000010bc6b000000132ead000000101f20000000127ba00000000f8a9600000011cf190000000efb810000001128dd0000000e71910000001088d30000000decac0000000fee9b0000000d6cbd0000000f5a130000000cf15a0000000ecb040000000c7a760000000e41280000000c07dc0000000dbc760000000b99650000000d3c960000000b2e240000000cc1700000000ac6260000000c4aa80000000a63690000000bd85d0000000a04370000000b6a3c00000009a8730000000b0039000000094db30000000a9a0000000008f88c0000000a37b800000008a68400000009d8dc000000085748000000097d75000000080af700000009255900000007c17800000008d08d0000000779f2000000087ec00000000735b700000008301000000006f2f600000007e42300000006b390000000079b0d000000067672000000075495000000063b9a0000000710a90000000602cd00000006cf6300000005cc0600000006905300000005973e0000000653990000000563d100000006191500000005318200000005e0b900000005023100000005aa7000000004d4a400000005763500000004a8330000000543c9000000047de500000005133400000004552400000004e44c000000042dd100000004b7340000000407f5000000048bb600000003e37e0000000461e200000003bfe4000000043968000000039e00000000041275000000037d5600000003ecff000000035dcf00000003c8e6000000033f6a00000003a6070000000320e100000003846c0000000304a900000003640e00000002e9870000000344e200000002cf560000000326d900000002b5bd0000000309d3000000029d5100000002ee090000000285b600000002d30b000000026f0300000002b91700000002592e00000002a00200000002442a0000000287e6000000022f880000000270a6000000021bec000000025a6000000002090a0000000244c700000001f697000000022fef00000001e48e000000021be700000001d3b000000002089600000001c35c00000001f5dc00000001b39300000001e3e600000001a46300000001d2a20000000195d100000001c1d600000001877d00000001b1b70000000179f200000001a22d000000016cae00000001933c00000001602c0000000184d20000000153e90000000177050000000148300000000169a7000000013cdf000000015ccb000000013193000000015046000000012718000000014437000000011cdf0000000138a50000000112cc000000012d7f00000001094d0000000122a100000001002000000001184100000000f76b000000010e2400000000eef900000001046900000000e6db00000000fb3600000000df0000000000f22900000000d74d00000000e98600000000cfc900000000e11c00000000c87800000000d91100000000c19400000000d13a00000000baff00000000c9c900000000b49800000000c29f00000000ae6b00000000bbb300000000a87000000000b50900000000a2a800000000ae8f000000009d0c00000000a85c00000000979e00000000a25400000000926f000000009c85000000008d6c0000000096e800000000886d00000000917c0000000083c4000000008c31000000007f43000000008721000000007af100000000825b0000000076dc000000007dc20000000072c900000000794d000000006ee600000000750e000000006b2a0000000070e5000000006789000000006cf300000000640a0000000069060000000060b100000000655b000000005d450000000061c6000000005a27000000005e5300000000571c000000005af50000000054290000000057b400000000515300000000548e000000004e9300000000518c000000004bf2000000004eac00000000496b000000004be50000000046af00000000492d0000000044570000000046810000000042010000000043f3000000003fba000000004187000000003d90000000003f41000000003b89000000003d1c00000000398a000000003af600000000379d0000000038e70000000035bd0000000036ec0000000033f40000000034fd00000000323a000000003324000000003091000000003154000000002ee3000000002f95000000002d56000000002de8000000002bc5000000002c47000000002a55000000002ac40000000028f700000000294c0000000027a40000000027e300000000266100000000268200000000252400000000252e0000000023e90000000023dd0000000022b200000000229500000000218c00000000215d00000000208000000000202f000000001f6e000000001f10000000001e67000000001df7000000001d66000000001ce1000000001c68000000001bd5000000001b7b000000001ad2000000001a930000000019e70000000019b50000000018f00000000018dc0000000018030000000018030000000017350000000017350000000016700000000016700000000015ac0000000015ac0000000014f80000000014f800000000144500000000144500000000139b00000000139b0000000012ed0000000012ed00000000124e00000000124e0000000011ab0000000011ab000000001119000000001119000000001089000000001089000000000ffd000000000ffd000000000f6c000000000f6c000000000ef0000000000ef0000000000e6b000000000e6b000000000df6000000000df6000000000d83000000000d83000000000d0f000000000d0f000000000ca6000000000ca6000000000c2d000000000c2d000000000bcb000000000bcb000000000b61000000000b61000000000b07000000000b07000000000aac000000000aac000000000a4f000000000a4f0000000009fb0000000009fb0000000009a20000000009a20000000009570000000009570000000009090000000009090000000008bd0000000008bd00000000087700000000087700000000082b00000000082b0000000007e00000000007e00000000007a70000000007a700000000076600000000076600000000072f00000000072f0000000006f20000000006f20000000006b90000000006b900000000067e00000000067e0000000006470000000006470000000006120000000006120000000005df0000000005df0000000005b30000000005b300000000058000000000058000000000055300000000055300000000052a00000000052a0000000005000000000005000000000004d90000000004d90000000004ad0000000004ad00000000049000000000049000000000046800000000046800000000044200000000044200000000041a00000000041a0000000003f80000000003f80000000003da0000000003da0000000003be0000000003be00000000039d00000000039d00000000038200000000038200000000036b00000000036b00000000034a00000000034a000000000335000000000335 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify4 : check (it pt1 3) pt4 = true := by decide +kernel
theorem sound4 : Sound pt4 := transfer sound1 3 verify4

def pt10 : State := ⟨10, 283, 0xd59bd553d467d299cf17ce5bce0bcbdbc823c7bfc6f7c6f5c563c4abc307c0abc04fc00dbf45bf07bc89bc49bbe1bba5bb85baa1b9b1b95bb901b88bb6c1b3fdb2f9b1a3b08baf7fa9c1a80fa7e5a5cda541a36da2d5a2bfa283a279a1b39e6d9dd19b97987d97f197519747958394a5944d93d393c3930f9287912190f390658eb78e5d8a21890385c785858557842d834581a181837f877f3f7e837e1b7e0f7d417ae17a677a6379fb77d57749759f71cb70696fbb6f8b6d6d6d6b6c2d6b336a776957685d67ef658d64e1638161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d1439540393f933f6b3eff3e2b3de13d753bdb3aad394f3905389538573767370b368535f33539343b342b3179314f308b2f6d2f192ec52e472e3d2d8f2ce32bff2b112a232995291528b1283f27ed279924c923cd238f22d5229f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270d090bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x5a245b80c7003ed320d2780056afe2f2f9003c729cc63800535d6154cf003a28b18a1400502b87e0580037f5248e4f004d196831680035d4df3abd004a25237eeb0033cba0c17300474de753cd0031d623d6460044929c0c1f002ff3a8b8df0041f222101d002e23767bcc003f6b7469bd002c64db1133003cfd9e68ef002ab64c51f1003aa7a12977002914f237ab00386897334d0027864f4a9e00363f9fd1a9002607d7d52f00342bddd56f002497dd34cb00322c82aa22002335d2caac003040c58e9e0021e08fe003002e67e5869400209882e13b002ca1288fcf001f5d39bc75002aebdceb59001e2de0452b0029475e909d001d0a03d0850027b2f7f1c8001bf0f7662b00262e135ba6001ae2a28f500024b8182dc80019deb2227d0023508148510018e498800a0021f6a5c4600017f3f6082a0020aa0c767e00170c6f04f1001f6adb9bc800162ca328d8001e373d864a0015562fa584001d0f69b895001488002162001bf2ec3b0e0013c1564254001ae1583f4d001302776c3f0019da3da54100124ad117430018dd3757420011999dea020017e9fe2b6a0010ef9d4d7f0016fff8c37d00104bdce14900161eec33b3000fae2dc8ef0015467db418000f16c26018001476598036000e85108fe90013ae2e001c000df8aaf37d0012edace2c4000d706ccc1b0012348ad127000ceeb177850011827fe3ab000c71dcabe20010d7458d8a000bf9c05e3000103299573d000b862e2b9f000f943d8bff000b16f9f84e000efbeeb963000aabe4ce70000e69743fe4000a44efe3ee000ddc94db1a0009e1de9c22000d551983ff00098267c43c000cd2d2679b0009263e1264000c558238cc0008ce00cb37000bdcfd667100087918989a000b6914e01100082727eb59000af99b97df0007d8757b90000a8e66a8e900078cabc5b1000a274a426a000743e54d200009c41ff9dc0006fdc1fae6000964bfd09c0006ba607ae400090904f63400067989fb990008b0cbfdf800063b25d3df00085bf294a30005ff1c879200080a8cc7450005c55728990007bc0def9a00058db4bc790007708f59e700055836a370000727f32ae1000524bd159e0006e21d59330004f33490c300069ef2af2c0004c377af0e00065e5902500004951d9a9b000620383ae6000468ff74030005e475ead300043e8b29390005aafbfea1000415b09a83000573b412db0003ee2120b300053e88a6c00003c830d3f100050b650a7f0003a3b257e80004da375827000380a5176a0004aae846d800035ef2884500047d68102c00033e8530c1000451a405d400031f509f680004278beec1000301490a060003ff0f0c330002e45d0a080003d81d8c540002c88df0430003b2a887030002adcaf99700038ea16a7b0002940a04f300036bf9df9700027b4152fe00034aa5284d0002635dc85900032a95dc9d00024c6a3a2400030bbfa1df00023653cfaf0002ee19eafa000221124d690002d192351600020c970b2c0002b62105970001f8e413ae00029bbc38130001e5f2725e000282587e510001d3995a52000269ec8c480001c1f719cc0002526ef32f0001b116648100023bd6912d0001a0a9c8ac00022626b6ce00019109ab3f0002113e4f99000181fcb7d00001fd21df1300017383ef490001e9ca977000016596780a0001d72f0c880001582f0e5f0001c548eaed00014b488d310001b411410c00013ed8fb6b0001a3817812000132e655060001939328d000012766af4500018440337600011c55a921000175829208000111a979430001675496f000010769882e000159b0b2830000fd897c7300014c91d5e10000f40b156900013ff2cf5d0000eae29503000133cec2b70000e20ff44900012820fb2b0000d999abd400011ce530c90000d172d95d00011217d91d0000c991216b000107b2722b0000c20642160000fdb2422a0000bac3dc7a0000f41373a70000b3c736470000ead24f130000ad0db2200000e1eb435e0000a691df3f0000d95b05b60000a05739460000d11e5ccf00009a5865da0000c931775c0000947e90e50000c191b22d00008ef174a50000ba3c1ba8000089981da80000b32de53500008473a6a10000ac644cef00007f808a270000a5dcb83900007abcf02900009f98328e000076242f330000998d0c60000071b95989000093bcadbd00006d76223700008e24c84e0000695fa00e000088c3507a00006570554e0000839626dc000061a6c76400007e9b6a2b00005dfc2160000079d0f38700005a7a0c84000075350c2300005718036a000070c5edc9000053d74f6400006c826831000050b54f4700006867c85400004db27ee7000064751b7c00004acbab57000060a8af6400004801839d00005d0126f10000455217730000597d4533000042bc64d90000561b576d0000403ed3c8000052da40f100003dd8318f00004fb8c1ec00003b8a18d300004cb5a64a00003948f195000049cfc622000037267d110000470604b5000035187758000044574f310000331e1d68000041c2a0f000003136b28600003f46f6da00002f60303900003ce3660c00002d9c8e8100003a970ca000002be6837a00003860ee7e00002a43a0380000364041ef000028b0e74d0000343435f70000272d3ab80000323d2602000025b809a00000305803dc00002450692300002e853627000022f6961a00002cc44d48000021a8cade00002b142774000020685814000029745c5100001f33db51000027e45ea900001e0ae2cf0000266370b300001cebe4e3000024f112ac00001bd8b7030000238cb6f900001acf8f4f00002235d588000019d005c8000020ebec24000018da246600001fae7a52000017ed840500001e7d0998000017070c0400001d5724a70000162abd8f00001c3c5864000015580af100001b2c444c0000148cfa1000001a267150000013c9b3cb0000192a845c0000130db4ca000018381c310000125835850000174edd9d000011a9f95c0000166e6a6d000011023c6a00001596713f00001060beec000014c69f7d00000fc51edc000013fea66200000f2ed4fe0000133e399a00000e9e702b000012852fd100000e137def000011d3013600000d8dc49d000011278c0400000d0d342b00001082ee5e00000c916c9500000fe425cf00000c1a1c9d00000f4b5a7600000ba7608800000eb8516a00000b38e8a500000e2ad45a00000acdd5c400000da2afde00000a67748900000d1fa8f000000a04982400000ca193eb000009a5b1fd00000c28401d00000948f82700000bb37c9c000008f10a7500000b431f8c0000089c613a00000ad6fdfd0000084a559c00000a6eef1e000007fb9c8300000a0acb88000007b010d1000009aa6d360000076752d90000094dafec0000072132fc000008f47015000006ddc36d0000089e900d0000069cd4e40000084bf1e30000065e4f05000007fc64c4000006221b79000007afd5bb000005e823b5000007662817000005b016f10000071f3fd200000579f898000006db041e000005463cd800000699571c000005146c700000065a2204000004e42e1c0000061d4cd8000004b5ffd1000005e2c1070000048954c3000005aa89550000045e760a000005744d3b000004353c4e000005401aab0000040d896a0000050dde05000003e6c00d000004dd8437000003c1f4fc000004aefb2d0000039e869c00000482316a0000037c5e3100000457181e0000035b837a0000042d9abe0000033bc56100000405abfa0000031d4e89000003df3cf3000002fff846000003ba440c000002e3565d00000396a995000002c8246b0000037463cd000002adeb0a00000353679600000294949900000333a7810000027c4c3b00000315179d00000264e99d000002f7ad530000024e6450000002db5d1400000238b3ef000002c01c8400000223ca07000002a5e1320000020fac860000028ca150000001fc4d3a00000274539d000001e994be0000025ceec1000001d79d6e000002466a11000001c63f2000000230be5c000001b548200000021bed45000001a538a500000207d74300000195c697000001f4818700000186c8bd000001e1e53b0000017863ac000001cffd4e0000016a98c5000001bebdee0000015d4bcf000001ae23990000015080860000019e2848000001442dfa0000018ec5be000001384faf0000017ff6390000012ce15d00000171b45c00000121cf7e00000163fafa000001172f1e00000156c4b30000010cedae0000014a0cc600000103180a0000013dce4f000000f99f050000013204c1000000f07f3d00000126ac73000000e7b5720000011bbfdd000000df3b4e000001113b8e000000d6f802000001071bfe000000cf1e51000000fd5ca8000000c76ed0000000f3fa55000000c0272a000000eaf179000000b92426000000e24007000000b2591c000000d9e53b000000abd143000000d1d518000000a58895000000ca11bd0000009f7fbc000000c2987b00000099af5d000000bb66780000009415d0000000b478dd0000008eaed3000000adcd65000000897c9a000000a76173000000847b2c000000a132dd0000007fa1e10000009b3ef50000007afceb0000009583b800000076772d0000008ffedb00000072281b0000008aae7f0000006df8cc0000008590af00000069f95100000080a391000000661c320000007be54c00000062669500000077540c0000005ec24600000072eef00000005b51340000006eb2c30000005800760000006a9ee000000054cedb00000066b1c400000051bb4100000062e9fa0000004ec4300000005f45f70000004be33e0000005bc4a200000049219f00000058669700000046795d00000055266100000043e2d6000000520505000000416b510000004f01580000003f0bd90000004c1a290000003cc391000000494e7a0000003a9096000000469d5d0000003872400000004405ae0000003667870000004186b1000000346ff90000003f1f3100000032899e0000003ccecf00000030b5490000003a93f90000002ee682000000386e340000002d34e1000000365ce80000002b930a000000345f0100000029fc7700000032741f0000002878a9000000309b3e00000026ff610000002ed3d40000002597480000002d1d31000000243c710000002b76bb00000022ee5600000029dfd400000021ab5400000028580c00000020744d00000026df700000001f48610000002573dd0000001e28210000002415af0000001d102300000022c4790000001c03a4000000217fa30000001b007f0000002046dd0000001a08200000001f19920000001918b80000001df7420000001831fa0000001cdfa7000000174cfb0000001bd2690000001676010000001acefa00000015a7ad00000019d50900000014e02d00000018e44900000014204000000017fc870000001367a2000000171d2c00000012b3b600000016460c0000001207620000001576bc00000011623400000014af2e00000010c30000000013eecf00000010297400000013358c0000000f94cd0000001283200000000f063600000011d79b0000000e7cdb0000001131e20000000df6340000001092580000000d76880000000ff8960000000cfba80000000f646d0000000c84930000000ed5c50000000c0ff80000000e4c410000000ba0850000000dc7d00000000b367a0000000d482c0000000acfb30000000ccd360000000a6d2c0000000c56cd0000000a0e490000000be49900000009b2350000000b76ac0000000959ec0000000b0cc80000000904e80000000aa6b100000008b1f40000000a446300000008629400000009e594000000081600000000098a4000000007cbe500000009323c0000000784bd00000008dd75000000074097000000088bfb00000006fea8000000083d2800000006bf0700000007f1530000000681ef00000007a8390000000645b30000000761d3000000060cef000000071dd200000005d5ea00000006dc7700000005a138000000069d78000000056d110000000660a1000000053c00000000062616000000050c4c00000005eda000000004deb900000005b73700000004b2a80000000582e2000000048858000000055057000000045f88000000051fac00000004382900000004f0b70000000411de00000004c38600000003ed3c0000000497e900000003c98b000000046ddb00000003a77700000004457a0000000385d5000000041e6e00000003659100000003f8d100000003470900000003d4900000000329aa00000003b191000000030d66000000038fdb00000002f1bd000000036f6300000002d76e00000003501100000002bded0000000331cd00000002a53c0000000314c5000000028da600000002f8bc0000000276be00000002ddc90000000260b500000002c3a1000000024b2c00000002aa750000000236a30000000292320000000222eb000000027ad8000000020fcf00000002646d00000001fd00000000024eac00000001eb550000000239c100000001da3600000002259300000001c99c00000002122b00000001b9d000000001ff5e00000001aa9500000001ed46000000019bbb00000001dbc8000000018d5100000001cae7000000017f6800000001bab000000001724800000001ab0d000000016574000000019c0f000000015908000000018d6c000000014d31000000017f720000000141bf0000000171ea0000000136bf0000000164d9000000012bef00000001583400000001213e000000014c1c00000001174f00000001406e000000010dd700000001353b000000010482000000012a4e00000000fb82000000011fc700000000f2e300000001159800000000eaa0000000010be900000000e2a700000001027600000000dae300000000f95d00000000d35800000000f08d00000000cc3c00000000e81e00000000c54700000000dfe900000000be8700000000d81000000000b80b00000000d07a00000000b19100000000c92700000000ab8900000000c20e00000000a5b900000000bb4400000000a02900000000b4b2000000009ab100000000ae5d00000000957600000000a84a00000000905300000000a260000000008b72000000009cbc0000000086ca0000000097360000000082450000000091df000000007dcf000000008cc90000000079900000000087e400000000758a000000008332000000007189000000007e9d000000006d96000000007a2f0000000069e50000000075fe00000000666c0000000071dd0000000062f7000000006ddc000000005f97000000006a16000000005c7800000000666b0000000059590000000062d5000000005667000000005f5a00000000537a000000005c120000000050af0000000058e3000000004e020000000055de000000004b6b0000000052e50000000048f000000000500a00000000466b000000004d42000000004421000000004a9f0000000041dd000000004804000000003fa8000000004588000000003d80000000004323000000003b7f0000000040d1000000003991000000003e980000000037aa000000003c760000000035de000000003a5f0000000034260000000038670000000032670000000036750000000030b700000000349c000000002f100000000032d0000000002d89000000003108000000002c11000000002f61000000002aa7000000002dc5000000002939000000002c3b0000000027ee000000002abe00000000269e00000000293e0000000025490000000027ec00000000241500000000268d0000000022ed0000000025330000000021ca0000000023eb0000000020b20000000022b4000000001f9d000000002186000000001e98000000002061000000001d96000000001f48000000001caf000000001e44000000001bbd000000001d32000000001add000000001c45000000001a02000000001b53000000001924000000001a6400000000185b00000000198500000000179a0000000018a90000000016cf0000000017d60000000016160000000017110000000015650000000016470000000014b200000000158f0000000014080000000014c70000000013680000000014190000000012d200000000136b00000000123a0000000012cf0000000011910000000012290000000011070000000011840000000010830000000010f4000000000ff2000000001063000000000f76000000000fd5000000000eff000000000f58000000000e8d000000000edb000000000e16000000000e5c000000000d9e000000000de9000000000d37000000000d74000000000ccb000000000d03000000000c62000000000c92000000000c07000000000c2e000000000ba2000000000bc2000000000b4a000000000b5d000000000af0000000000b04000000000a97000000000aa7000000000a47000000000a550000000009f8000000000a010000000009ad0000000009af0000000009680000000009640000000009170000000009130000000008d30000000008c700000000088f00000000087900000000085100000000083800000000080f0000000007f50000000007d40000000007b200000000079500000000077500000000075c00000000072f00000000071f0000000006fa0000000006ef0000000006be0000000006b800000000068500000000068500000000065200000000065200000000061f00000000061f0000000005f20000000005f20000000005c40000000005c400000000059600000000059600000000056a00000000056a0000000005440000000005440000000005190000000005190000000004ef0000000004ef0000000004cb0000000004cb0000000004a70000000004a700000000048500000000048500000000046000000000046000000000044300000000044300000000041c00000000041c0000000003fe0000000003fe0000000003e40000000003e40000000003c30000000003c30000000003a80000000003a800000000038b00000000038b00000000037200000000037200000000035800000000035800000000033c00000000033c00000000032500000000032500000000030f00000000030f0000000002fc0000000002fc0000000002e40000000002e40000000002cd0000000002cd0000000002b70000000002b70000000002a50000000002a500000000029400000000029400000000027d00000000027d00000000026c00000000026c00000000025e00000000025e00000000024d00000000024d00000000023f00000000023f00000000022d00000000022d00000000021b00000000021b00000000020f00000000020f0000000001ff0000000001ff0000000001f10000000001f10000000001e40000000001e40000000001d60000000001d60000000001cb0000000001cb0000000001be0000000001be0000000001b10000000001b10000000001a20000000001a200000000019900000000019900000000019000000000019000000000018600000000018600000000017900000000017900000000016f00000000016f00000000016600000000016600000000015800000000015800000000015400000000015400000000014900000000014900000000013f00000000013f000000000139000000000139000000000132000000000132000000000127000000000127000000000124000000000124 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify10 : check (it pt4 6) pt10 = true := by decide +kernel
theorem sound10 : Sound pt10 := transfer sound4 6 verify10

def pt22 : State := ⟨22, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x1a6f579e73001213530c3a00196ca0ddb8001164dcd833001873d3458a0010bcdb7f5a0017848d91a500101b1eccfe00169e8a708d000f7f04e85c0015c13e3775000ee9815f530014ec6bb79c000e599c6ca100141fc19e69000dcf2e59b000135aec12fc000d49f1cd6900129d9eb97d000cc9c661560011e792abcf000c4e2aed600011387d612c000bd6546a560010901c2119000b63d1f184000fee2d87f2000af6010987000f5270ea6d000a8c49829b000ebcaa35b4000a269b8e03000e2c9ed4de0009c495aab2000da2168c260009664ad043000d1cdb224700090bac3553000c9cb8e29d0008b4820ce0000c217fb8390008609bb6f4000baafae14100080fd49a3f000b38fe8fff0007c2152df4000acb5e7ca7000777568908000a61f381ce00072f6da09e0009fc8c80330006ea3b0ae500099b0621840006a79fd38800093d6bcffd0006673c7d800008e333feaf0006298b31c600088c6f2b5b0005ee2be729000838fb60af0005b501a8960007e8b9070b00057e0d228600079b8738630005493170870007514876cc0005162f0591000709e814980004e53adb0a0006c5393e160004b60ac5140006832ab908000488a2231c000643a2049200045d025aa600060686af4e0004330ac8990005cbc0e46e00040a92cf0700059339c3400003e34efe8400055cdb564b0003bdecbe5f000528907f36000399f2b0d10004f644b8400003775116270004c5e4863e000355fde68a0004975df308000335ebaf6d00046a9d2c38000317060ba200043f91b6dc0002f954d9750004162ad5810002dcbe33f70003ee5874600002c13438a50003c80c98200002a69b83fb0003a3354a5c00028d2548f600037fc5e41b0002749f1bbe00035db0832e00025cf889ab00033ce805d50002463ee4fa00031d5fe4b90002305d5d4a0002ff0b519200021b5883050002e1df0761000207142edc0002c5cf54830001f39e01300002aad175240001e0e1ab8a000290db0baa0001ced9f616000277e20c280001bd80f44700025fec725d0001accc8173000248d0d6b000019cb66d3f00023296c42700018d3fd2a400021d35751500017e5c07de000208a4b75400017008900c0001f4dc8e6d0001623a4c4b0001e1d55557000154d094ed0001cf87ff670001480be7950001bdecca8500013bc37c830001acfd42bb00012ff01b1c00019cb2d6d10001247c5f0400018d073fe70001198121c700017df4605c00010eeeed9900016f7502c6000104c8e21800016182533e0000fb0560ea00015417b27b0000f1a130680001472fa3c50000e895de5f00013ac567f10000dfe1eb8200012ed415cd0000d780ac600001235709a20000cf71a70800011849e4910000c7ae7e1d00010da863510000c03764f80001036e4cb50000b9072b700000f997e3f60000b2190dee0000f0213c4f0000ab7088220000e706b2690000a50818a90000de45c86000009edd97ad0000d5d90cc6000098ec58740000cdbe4ebb0000933412440000c5f2931700008db3bf150000be728a290000886053360000b73b765200008340f8600000b04a96a600007e5a75350000a99d37f700007994e5ef0000a3345bee0000750b1af700009d063e16000070ab96540000971438f900006c769ed90000915c4d4a0000686a958700008bdbb53e00006484e18600008690958f000060c476e500008178e59b00005d269ac200007c92b25c000059ad0b81000077dc1ac300005655070c0000735352e60000531d0a8b00006ef693f90000500134f500006ac433d700004d05cf31000066ba8f6a00004a25b409000062d82a8800004762637c00005f1b7d83000044b7a79c00005b831ab2000042261ace0000580d9f0b00003faf2be0000054b9ca2800003d4f1585000051868e9300003b035ff300004e720320000038d09c9700004b7b59c2000036b2db15000048a1728d000034a94532000045e33515000032b388540000433f948c000030cfaf0a000040b5991600002efec23700003e444fe200002d3e945200003bea985400002b89b6e7000039a7aad3000029eae5fb0000377aaaba0000285b676600003562c39f000026db18510000335f25a7000025694cea0000316f0cad0000240534be00002f92c943000022ada82800002dc77ca9000021633fe000002c0d92e90000202466b100002a645e1400001ef2b985000028cb443e00001dcc11a000002741a44b00001cb0c782000025c6f07a00001b9e75cd0000245a865400001a97df3f000022fbe4ae0000199a67c1000021aa858e000018a6d901000020660f4a000017bc38c500001f2db5ec000016dac48700001e0130fa000016015a3000001ce000b100001530551c00001bc9be7300001467291700001abe0c23000013a55a74000019bc69a8000012eab44e000018c482ec00001236a2fd000017d5f9720000118995ef000016f0721e000010e085830000161395ab000010406f1b0000153f105200000fa63f7b00001472903700000f11ca54000013adc87700000e82c1cc000012f06ca300000df8c3380000123a373d00000d7455d90000118ae5d300000cf3c1c0000010e22d3500000c78e27c0000103fd22400000c02bb4f00000fa3972c00000b90f8b600000f0d973500000b235d1700000e7ce9f500000ab9b28600000df1ae1700000a540cb600000d6bc32d000009f2078d00000cead30200000993e90800000c6ebe970000093940ac00000bf75c97000008e1f47b00000b8474890000088d8b0200000b15e08a0000083c97cc00000aab770f000007eea3f400000a450f3b000007a36f18000009e282d50000075b1e9c00000983abbb00000715831c0000092866b6000006d1b298000008d0913300000690d0a10000087c092e00000652bd060000082ab1af00000616e318000007dc6781000005dd63ba000007910fab000005a60090000007488d7300000570833e00000702c5b30000053d2867000006bf9c820000050bb4b90000067ef9c0000004dc113f00000640c4da000004ae258200000604e69200000481d521000005cb482c000004573f5600000593dd580000042e42bf0000055e7dd900000406ce0f0000052b1f9a000003e0cbf0000004f9cbc6000003bc3df8000004ca354b00000398fe4d0000049c68030000037719ca0000047052cb00000356751600000445e52b00000336d0160000041d0feb000003188c6b000003f5c1ad000002fb4b49000003cfed57000002df39f7000003ab8469000002c3cf6c00000388785c000002a9cef200000366bcd700000290c461000003464511000002787b890000032704d300000261272400000308f0560000024ac7bb000002ebfc7e000002353aed000002d01e320000022074fc000002b54b1f0000020c79750000029b7a75000001f9388700000282a330000001e6b23a0000026ab6ad000001d4d49d00000253af81000001c3a3200000023d84e8000001b304ce000002282e92000001a2f80200000213a530000001939dd3000001ffdfc400000184d655000001ecd7b6000001767ce0000001da85ca00000168c7e1000001c8e30c0000015b807c000001b7f3110000014ec384000001a79b310000014281a000000197df9d00000136b64d00000188ba660000012b2e180000017a2618000001203b7a0000016c1d2400000115b11b0000015e9a510000010b88c300000151992c00000101c1e70000014513c1000000f850390000013905cf000000ef3c250000012d6b20000000e67ea60000012240cc000000ddf525000001177fbc000000d5dac40000010d24e7000000ce0a02000001032d27000000c67b53000000f9945d000000bf3ef5000000f056ed000000b84669000000e771cb000000b18c6a000000dee161000000ab147e000000d6a2d2000000a4d6b1000000ceb2b20000009ed61a000000c70e30000000990bbd000000bfb2850000009372e4000000b89d170000008e146c000000b1cb0900000088e2da000000ab3a4000000083d047000000a4eb4f0000007f03320000009ed4bd0000007a655700000098f81900000075e9c00000009353490000007199a80000008de4e50000006d78f300000088a94d000000697e1f000000839f6300000065a9e60000007ec57f00000061f7f00000007a19b00000005e68a4000000759a1a0000005afb7500000071456100000057a89f0000006d19b50000005479310000006915be0000005165f80000006537f50000004e7338000000617eb70000004b9b3c0000005de8da00000048dd510000005a755d000000463a3f00000057223000000043aeb600000053ee9b0000004132b900000050d97d0000003ed5f90000004de1660000003c86f40000004b05850000003a551f0000004844c500000038395b000000459e64000000362e6900000043122e0000003437a4000000409ca400000032534c0000003e3e5f0000003082260000003bf6970000002ec18700000039c4330000002d11fe00000037a6b00000002b70d6000000359d4300000029df9400000033a6f3000000285ca700000031c35900000026e56b0000002ff17a000000257eff0000002e30ce0000002421b90000002c80a600000022d5140000002ae083000000219128000000294f84000000205c4800000027cd780000001f31210000002659950000001e124400000024f36e0000001cf827000000239aa30000001bed7b000000224e4d0000001aebe4000000210e3e00000019f44e0000001fd9e500000019061a0000001eb10600000018205f0000001d93020000001740fb0000001c7f76000000166b3f0000001b76d1000000159d510000001a770100000014d4440000001980d700000014149a000000189395000000135c2700000017af1c00000012aa5700000016d2de00000011ff3000000015fee2000000115a9e00000015328b00000010bbf1000000146dea0000001022e000000013b0310000000f8f0c00000012f99f0000000f00c10000001249a70000000e73c300000011a0340000000defb700000010fcd60000000d7048000000105f7d0000000cf45d0000000fc8020000000c7e0e0000000f35ee0000000c0b500000000ea9250000000b9d920000000e21ac0000000b33e70000000d9f110000000ace030000000d213b0000000a6b860000000ca7fc0000000a0c8b0000000c336f00000009b0d30000000bc2e00000000958770000000b56790000000902e30000000aede700000008b0b40000000a89360000000861850000000a282b0000000815a100000009cac000000007cc4600000009709d0000000785d10000000919d9000000073f9600000008c63a00000006fdab0000000875a000000006be5d0000000827e50000000680fb00000007dcf500000006463f0000000794e8000000060d76000000074f5a00000005d621000000070c4200000005a16e00000006cbbd000000056ea3000000068d7a000000053da9000000065193000000050e4d0000000617cc00000004e09300000005dfff00000004b48000000005aa88000000048a500000000576b40000000460c20000000544d70000000439760000000514bc0000000413a600000004e66600000003eed000000004b9b800000003caf6000000048ead00000003a8820000000465320000000387d2000000043d2c0000000367e10000000416a000000003497900000003f169000000032c0e00000003cd88000000030f9a00000003ab1a00000002f43e0000000389c900000002da070000000369b900000002c059000000034ab300000002a7ae000000032ced000000028ff600000003102d0000000278d700000002f4680000000262e300000002d9a0000000024dbd00000002bfea00000002392600000002a71600000002257a000000028f1f0000000212870000000277fe00000001ffcc0000000261b600000001ee12000000024c4000000001dcef00000002378900000001cc9800000002238700000001bc4600000002104c00000001acee00000001fdb3000000019e1300000001ebc3000000018fd500000001da8a00000001821d00000001c9d80000000174db00000001b9c900000001681e00000001aa4a000000015bd7000000019b59000000014fd0000000018cf0000000014455000000017f070000000139330000000171a2000000012e870000000164b60000000123f400000001584f0000000119c5000000014c3b0000000110540000000140a500000001071800000001357300000000fe27000000012ab400000000f56d00000001204c00000000ed2700000001164300000000e50e000000010c8700000000dd4a00000001032f00000000d5d500000000fa2600000000cea000000000f17b00000000c7a900000000e90600000000c0d400000000e0ea00000000ba5000000000d90f00000000b3f900000000d19a00000000ae0000000000ca4c00000000a7fc00000000c33b00000000a26600000000bc70000000009cf100000000b6030000000097af00000000afbc00000000929e00000000a99e000000008dc600000000a3c9000000008909000000009e2c0000000084750000000098af000000007ff9000000009377000000007bbb000000008e680000000077ab0000000089880000000073a00000000084d3000000006fcb00000000803c000000006c1d000000007be00000000068880000000077b000000000650e000000007390000000006198000000006f94000000005e62000000006bd4000000005b4e00000000682600000000583a000000006496000000005560000000006126000000005289000000005dd4000000004fd2000000005ab7000000004d4300000000579b000000004abf0000000054a20000000048440000000051c80000000045f4000000004f060000000043b2000000004c5e0000000041810000000049ca000000003f6300000000475b000000003d3c0000000044f3000000003b490000000042a700000000395a00000000406200000000378a000000003e4f0000000035c6000000003c3400000000340a000000003a3000000000325f0000000038440000000030bb000000003675000000002f3e00000000349b000000002dc10000000032e4000000002c4500000000312c000000002ae1000000002f9a00000000298c000000002e08000000002838000000002c8b0000000026ec000000002b1b0000000025b90000000029b300000000248a00000000285600000000235c0000000026fb0000000022410000000025c600000000212900000000248a000000002025000000002352000000001f2d00000000222f000000001e2e000000002108000000001d35000000001ffb000000001c58000000001efb000000001b77000000001df8000000001aa0000000001cff0000000019c9000000001c150000000018fc000000001b3300000000183f000000001a4700000000177a00000000197b0000000016c00000000018a500000000160e0000000017df00000000156f0000000017170000000014ba0000000016650000000014220000000015b100000000138c0000000014fd0000000012f000000000145200000000125f0000000013b20000000011c800000000131700000000114700000000127a0000000010c10000000011eb00000000104b000000001159000000000fc40000000010cf000000000f5f000000001055000000000ede000000000fc6000000000e73000000000f5f000000000e01000000000ed8000000000d9e000000000e69000000000d38000000000df4000000000cdb000000000d89000000000c74000000000d25000000000c1a000000000cc1000000000bbf000000000c54000000000b6d000000000bfe000000000b16000000000b9d000000000ac9000000000b4b000000000a7b000000000af2000000000a2b000000000a990000000009e3000000000a4e00000000099c0000000009fe0000000009570000000009b100000000091100000000096d0000000008db0000000009210000000008940000000008e600000000085700000000089a00000000081a00000000085d0000000007e600000000081a0000000007b20000000007e50000000007720000000007a800000000074100000000076a00000000071600000000073b0000000006dd00000000070c0000000006b40000000006d30000000006870000000006a700000000065c00000000067800000000062d00000000064b00000000060300000000061a0000000005db0000000005f30000000005b50000000005c900000000058a00000000059d00000000056900000000057700000000054100000000054e00000000051c0000000005240000000004f90000000004fe0000000004d40000000004df0000000004ba0000000004bf00000000049800000000049c00000000048200000000048300000000046700000000046300000000044500000000044500000000042900000000042700000000040f0000000004040000000003f60000000003ea0000000003d70000000003ce0000000003bd0000000003ae0000000003a400000000039800000000038a00000000037900000000037200000000036500000000036100000000034e00000000034d00000000033600000000033600000000032400000000032400000000030e00000000030e0000000002fb0000000002fb0000000002eb0000000002eb0000000002d50000000002d50000000002c30000000002c30000000002b10000000002b100000000029f00000000029f00000000028c00000000028c00000000027e00000000027e00000000026e00000000026e00000000026300000000026300000000025300000000025300000000024900000000024900000000023b00000000023b00000000023000000000023000000000022600000000022600000000021900000000021900000000020d00000000020d0000000001ff0000000001ff0000000001f30000000001f30000000001e70000000001e70000000001d60000000001d60000000001cd0000000001cd0000000001c10000000001c10000000001b90000000001b90000000001b20000000001b20000000001a50000000001a500000000019a00000000019a00000000019100000000019100000000018b00000000018b00000000018100000000018100000000017900000000017900000000017200000000017200000000016800000000016800000000016000000000016000000000015500000000015500000000014b00000000014b00000000014400000000014400000000013c00000000013c00000000013700000000013700000000013100000000013100000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify22 : check (it pt10 12) pt22 = true := by decide +kernel
theorem sound22 : Sound pt22 := transfer sound10 12 verify22

def pt36 : State := ⟨36, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0xe28bbaaa8000994f227d4000d9e59773d000938a0289e000d1942a7080008dfb6cfeb000c99435c6800088a1ac603000c1e36a19300083779140a000ba7d1e3e80007e85826b7000b35f4736c00079c2f3dfd000ac872f71e000752e673d4000a5f20a4fd00070c5f44a70009f9d4c2130006c8826e2c00099869729c000687100f1400093ab6eedd0006479d0eb50008e0999d0600060af8fe18000889ee8b670005d0d102db000836933d58000598d56c880007e66797f8000562fc38c50007994c5a1400052f0e39c500074f23735e0004fd1cd2ed000707cff8410004cd18f8d40006c3364c7700049eead1dd0006813cc39400047273e00f000641c72f57000447a6bb5f000604be2c8100041e7554380005ca0a13ec0003f6da8b3700059195fbbb0003d0bdf7e100055b47a6c90003ac1258310005270c3778000388c2e25d0004f4e9d80c000366a27f1f0004c496e8de000345ef4f010004961c490900032675130800046967d80c00030826396c00043e68b31b0002eb03b43d0004150d46cc0002cefc62f40003ed45d2de0002b3ef457f0003c70749a4000299f7d0550003a239b538000280f0bd7c00037ed3e15a000268daee6e00035cc7a319000251b54be200033c07e95000023b72dc8900031c87fa1f000225fb74510002fe3b9b070002112704130002e1170f3c0001fd50e0ab0002c50f0d440001ea3a65f80002aa189c5b0001d7d8d02500029029509e0001c629e0ad00027737914e0001b5242f0f00025f38c5c10001a4bdea0e000248241e0a000194fb9718000231f0a4e7000185ce6bed00021c95c3e80001772f76ff0002080c0044000169106f080001f449bdbc00015b8aa9160001e148393900014e84dd940001cf0006ce000141f48f660001bd6a1e13000135e354810001ac7fce2300012a449f6d00019c3a3be800011f1ae59200018c935fb200011456acb500017d84f75e000109fff1d600016f0942450001000b8c720001611ab4b90000f677752c000153b3ee9e0000ed3f3ff8000146d82a220000e45f0deb00013a7132c40000dbd2d33f00012e8317010000d39ae2700001230925ea0000cbb0bd3c000117fefcf40000c412d5ae00010d6055d90000bcbbaacb00010329182f0000b599cc3f0000f9557f5c0000aecfe16f0000efe162e80000a8482bd80000e6c94f5f0000a1fe8d670000de09c12400009be7548e0000d59f5adf00009610627e0000cd86d6fd00009070fad50000c5bd6c0b00008b0ae3720000be3f71c2000085d968ff0000b70a6d31000080da19720000b01b6f3d00007c0a65710000a96fed6100007768e6d30000a305465e000072f346b100009cd8fdd200006ea95cc1000096e8bcc400006a877ab2000091323a300000668e420c00008bb33350000062ba570200008669a74d00005f0a090f000081537c5f00005b7eb31200007c6ebee900005815670b000077ba19fc000054ccb4e100007332a1d0000051a2baa300006ed72a9000004e96d60300006aa61b6100004ba8bf170000669dad94000048d27747000062bc698000004618011700005f00d5210000437baaac00005b697e1d000040f0c8f3000057f6efc000003e85bcdd000054a3eb0a00003c310345000051712b3e000039f3117800004e5d9e24000037caaf9400004b67c722000035b6fdba0000488ea7d7000033b71ebe000045d12887000031c99eff0000432e3dd300002fef406b000040a4e5d400002e26e76a00003e3429d100002c6f7c2d00003bdb15ef00002ac713b800003998c5670000292fe97f0000376c579a000027a749d70000355500a00000262e0d7400003351ee74000024c1c04a000031625ca000002362fe0e00002f858ce30000221231a200002dbad34b000020cd94e300002c019f2200001f94000c00002a58ea0a00001e67b49f000028c0455e00001d4697d800002737169b00001c301b2b000025bcc75000001b244d7d00002450c76500001a220578000022f2918700001929b61c000021a1a3680000183a5fcb0000205d6232000017511a1800001f2562d9000016738cf300001df92e870000159e273b00001cd8538b000014d0db6d00001bc261e10000140b33c600001ab6f0b40000134cdd98000019b62b680000129554c8000018be869f000011e4ccd8000017d03cc10000113a6d2e000016eaf04a0000109701f70000160e4ead00000ff988650000153a015300000f621e250000146dbc2b00000ecf69a4000013a927c300000e430081000012ebff0100000dbb764c00001235f99300000d393bae00001186e78400000cbbb66a000010de5b1700000c4324220000103c2d7300000bcec62700000fa019c000000b5ee59600000f09e8eb00000af3483d00000e79686e00000a8b988b00000dee534600000a27b5ce00000d687c82000009c753e100000ce7b0ff0000096ab7ac00000c6bbffc00000910359700000bf47a5d000008ba7e7100000b81b34900000867ee9500000b133e93000008186f6600000aa8f311000007cbd9a100000a42a78a00000781ebc0000009e0368e0000073af7ca000009817c55000006f60c930000092650b9000006b437ea000008ce937a00000674ecae0000087a23b300000637fa37000008291008000005fd3c6b000007dadb27000005c498840000078f95980000058e1bb6000007472e44000005598dda00000701764d000005271680000006be5d38000004f679f00000067dccf9000004c7abce0000063fa6e30000049a626500000603d6750000046ef3ae000005ca45b600000445198600000592de640000041cc2d80000055d8c12000003f5f7f60000052a39fb000003d09dbc000004f8d55f000003ac3a68000004c94b710000038966410000049b8a0f0000036813980000046f816900000347f38b000004451ec5000003290f590000041c53670000030b5347000003f50fe9000002ee98fc000003cf4598000002d30365000003aae592000002b870fb00000387e2c00000029ed365000003662fce0000028628a800000345c01d0000026e5a0d0000032687e400000257777000000308802f000002417122000002eb93190000022c39fe000002cfbb9800000217cc1f000002b4fe720000020423fb0000029b320d000001f12e3e000002825cb8000001def3e20000026a756a000001cd65000000025372fe000001bc5efe0000023d4da2000001ac133600000227fbb50000019c55700000021375e70000018d3c13000001ffb4f80000017e7aa6000001ecb0bf000001707cc6000001da627c0000016300d8000001c8c36400000155eeaf000001b7cce2000001495fb0000001a778b20000013d512100000197c0af00000131b6b6000001889eda00000126853e0000017a0da90000011bc1680000016c086c0000011160f50000015e8a420000010763c7000001518b1c000000fdc30300000145083b000000f47f8500000138fca1000000eb8adf0000012d6420000000e2e2cb000001223ac9000000da9c4c000001177b7b000000d2a3f40000010d22cf000000cae5bf000001032ccf000000c380f9000000f995bf000000bc56fd000000f05f88000000b5777d000000e77bfc000000aed881000000deecec000000a87ad4000000d6af70000000a24140000000cec0840000009c58e2000000c71d1b00000096a7fb000000bfc298000000912baf000000b8ae3c0000008be461000000b1dd3700000086ca76000000ab4cd500000081e230000000a4fafd0000007d29460000009ee634000000788bb3000000990a9b000000742a420000009366640000006ff0540000008df7e80000006bd9fc00000088bd1b00000067f0db00000083b3d4000000642c2e0000007eda7b0000006088890000007a2f1b0000005d092600000075b04500000059a8a4000000715c0f0000005668910000006d30ea00000053469b000000692d43000000503ee5000000654fcb0000004d56530000006197020000004a867e0000005e01b200000047c7050000005a9035000000452dbe000000573d4800000042adac0000005409d9000000403fd700000050f4d10000003de9c00000004dfd620000003bad2a0000004b217c00000039847a0000004860ad00000037716f00000045b9f8000000357044000000432c6c00000033817b00000040b6d100000031a5be0000003e58a70000002fd8350000003c10c70000002e1e0c00000039de7f0000002c72e000000037c10e0000002ad94200000035b78e000000294e0b00000033c14f00000027d13400000031dda500000026623e000000300bc100000025005c0000002e4ae800000023a6d20000002c9ae9000000225dfd0000002afa7b000000211ced00000029698e0000001feb9400000027e7740000001ec6600000002673b00000001daa48000000250e1f0000001c98c200000023b4fe0000001b918e00000022687d0000001a948000000021286800000019a0680000001ff3e400000018b5780000001ecaaf00000017d22b0000001dac8f00000016f8070000001c98cc00000016253e0000001b8f400000001559090000001a8f600000001495f700000019990300000013d7ba00000018abb000000013227400000017c6e50000001271f500000016ea7700000011c9a500000016163a0000001126720000001549b90000001089ca0000001484ae0000000ff02100000013c6fc0000000f5e8600000013101f0000000ed22c000000125ff00000000e4b2400000011b6490000000dc9400000001112d00000000d4be10000001075390000000cd1f50000000fdd720000000c5d160000000f4b7d0000000bec620000000ebe6e0000000b7e960000000e36bd0000000b15e60000000db3ea0000000ab11f0000000d35cf0000000a50080000000cbc4700000009f2730000000c474b0000000998650000000bd6740000000941840000000b69de00000008edc90000000b0125000000089ca90000000a9c2f000000084ee60000000a3af00000000801b400000009dd4400000007b95e0000000982f700000007738a000000092bd0000000072fc500000008d80000000006eebd00000008870300000006afd700000008393900000006739500000007ee0e00000006397600000007a5a700000006018200000007600100000005cb7d000000071cc300000005974c00000006dc1c0000000564fe000000069db700000005347400000006617d00000005055900000006278600000004d81e00000005ef8d00000004ac9600000005b99a0000000482ca0000000585be000000045a7e00000005538e0000000433da00000005234c000000040d2400000004f4e000000003e8ef00000004c80200000003c624000000049cb100000003a4710000000472f30000000383f0000000044ac60000000364a800000004240c00000003463100000003fe8d00000003292d00000003da99000000030d1e00000003b7dc00000002f22400000003965b00000002d81300000003761d00000002bec80000000356e200000002a66900000003390a000000028f11000000031c0000000002782200000003002900000002626b00000002e53a000000024d8f00000002cb4400000002393400000002b23400000002255e000000029a2100000002126c0000000282c400000002005b000000026c4b00000001ee840000000256bb00000001ddb90000000241cf00000001cd76000000022da700000001bda5000000021a3f00000001ae6c00000002078d000000019fde00000001f5700000000191a000000001e3fa0000000183df00000001d3300000000176ac00000001c2ee0000000169d800000001b336000000015d9300000001a4240000000151d300000001959800000001466c00000001879c000000013b73000000017a0d0000000130c9000000016cfd000000012668000000016070000000011c8d0000000154430000000112ec0000000148890000000109f0000000013d2f0000000100e100000001324100000000f8530000000127b000000000eff7000000011d8900000000e7e90000000113c200000000e035000000010a4700000000d8c300000001012300000000d19c00000000f85000000000cabd00000000efc100000000c3f700000000e78000000000bd7700000000df8b00000000b73b00000000d7d300000000b13500000000d06f00000000ab3200000000c95800000000a57300000000c26c00000000a02000000000bbc9000000009add00000000b56e0000000095d900000000af460000000090dd00000000a94e000000008c3300000000a39a0000000087a0000000009e180000000083440000000098c4000000007f04000000009391000000007ae5000000008eb40000000076ea0000000089ea0000000072fe00000000854e000000006f400000000080de000000006b96000000007c9a00000000682600000000786e0000000064af00000000746400000000617d00000000707b000000005e50000000006cc3000000005b430000000069220000000058690000000065a200000000559b0000000062470000000052da000000005f06000000005037000000005bd8000000004da10000000058e2000000004b340000000055f30000000048e200000000532500000000468500000000506e000000004457000000004dbf000000004244000000004b470000000040260000000048e5000000003e1e00000000467e000000003c23000000004435000000003a48000000004216000000003883000000003fee0000000036ba000000003ddb000000003510000000003be10000000033760000000039f80000000031e100000000382800000000306d00000000365e000000002ef40000000034a5000000002d7e000000003300000000002c2700000000316c000000002adc000000002fde000000002994000000002e63000000002854000000002cff00000000270d000000002b960000000025e9000000002a3d0000000024c40000000028e30000000023ac0000000027b600000000229a00000000267400000000218a00000000254a000000002089000000002422000000001f8e000000002307000000001ea70000000021e6000000001dbe0000000020de000000001cd7000000001fd7000000001c04000000001ede000000001b36000000001de7000000001a6a000000001cff00000000199e000000001c230000000018e8000000001b5200000000182e000000001a7f00000000177e0000000019a60000000016ce0000000018ec00000000162500000000182e0000000015870000000017750000000014f30000000016c600000000145400000000160f0000000013ba00000000156f0000000013370000000014d30000000012ac00000000143500000000122e00000000139f0000000011a20000000013100000000011270000000012860000000010b30000000011f300000000103c000000001171000000000fc30000000010ef000000000f59000000001078000000000efd000000000ffd000000000e91000000000f91000000000e36000000000f23000000000dd9000000000ebb000000000d76000000000e4f000000000d1e000000000df2000000000cc2000000000d8f000000000c70000000000d30000000000c17000000000cd9000000000bc8000000000c79000000000b6d000000000c1e000000000b2b000000000bcd000000000adc000000000b6f000000000a93000000000b2b000000000a47000000000ad9000000000a07000000000a8c0000000009c0000000000a3c0000000009860000000009f60000000009470000000009b40000000009110000000009750000000008d400000000093300000000089c0000000008fc0000000008660000000008bd0000000008310000000008870000000007ff00000000084d0000000007cb0000000008120000000007a20000000007e30000000007780000000007b100000000074b00000000078300000000071f0000000007580000000006fa0000000007260000000006cc0000000006ff0000000006a30000000006d00000000006790000000006a700000000065900000000067900000000063600000000065800000000060400000000062d0000000005dd0000000005fe0000000005c00000000005d80000000005960000000005b900000000057a00000000059000000000055700000000057000000000053600000000054c0000000005110000000005280000000004ef0000000005010000000004d00000000004e20000000004b80000000004c400000000049b0000000004a800000000048300000000048d00000000046500000000046f00000000044800000000044f00000000043000000000043500000000041300000000041d0000000004010000000004050000000003e60000000003e90000000003d50000000003d50000000003bf0000000003bc0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify36 : check (it pt22 14) pt36 = true := by decide +kernel
theorem sound36 : Sound pt36 := transfer sound22 14 verify36

def pt50 : State := ⟨50, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x9e34686580006a41c0ba7000982b9a43b00066432968e000925dda28b000626a2de5b0008cc8e61ba0005eb5eb141000876b227700005b228324200082414f82b00057b5f6d770007d4a00e84000546a1b13d0007883538d3000513e3b00100073eb5439c0004e30b846f0006f803ce520004b40b64bd0006b406796b000486b92cb6000672a18baa00045ac8742a000633bc363f000430c845e90005f73e1ffd000408812a810005bd0f3f9d0003e1b9f1490005851937850003bc6c08b500054f46409500039873b0af00051b816707000375da7f990004e9b6812800035497915e0004b9d2529800033498036900048bc2f5e1000315c9408000045f74c7c30002f821ee83000434d77c270002db96e06600040bda95270002c02520a20003e46f80d80002a5bc19ed0003be83f40c00028c51badf00039a0ac870000273d9204d00037708512700025c32c3a7000355492b6e000245893ef1000334d38f6900022fb7d2a60003159ada7000021ab598550002f793459900020682e47f0002dab090d90001f31545100002bee7c0440001e05467840002a43120450001ce543c6f00028a7bf8ed0001bcf98d50000271c1e1c80001ac466ef3000259f8f94e00019c3a179c00024318223700018ccab50300022d167cea00017de7d67f000217eb830600016f75dc610002038f048d000161b417420001eff9231400015476c1140001dd2236c8000147b765120001cb02fbb900013b7377000001b994c0b800012fa514830001a8d0210e00012444c965000198aef6c300011955d88b0001892b028d00010ececff700017a3e4757000104aa0cc100016be38dcd0000fade237900015e14206d0000f17be944000150cb48ba0000e872a57f00014403d8e60000dfbb0a38000137b8e8440000d75b482d00012be5ccb50000cf4ad94500012085bcad0000c78b58c80001159484510000c012320400010b0dc4840000b8e55afa000100ed7a640000b1fcaa0f0000f72fc6e30000ab568baa0000edd0ea200000a4f04c950000e4d3277800009ec687820000dc26f9ff000098d7824d0000d3cf39a800009322c7600000cbc8a04a00008da4212c0000c4101df70000885a04ef0000bca2b720000083411fce0000b57d904500007e4d4e0d0000ae9e08490000799662450000a801377b0000750d5b1d0000a1a4b5c2000070af6c8b00009b860efd00006c742cf7000095a2e95c00006865e49100008ff8fcc30000647e212b00008a8656f6000060be04330000854869e800005d2282960000803d7a96000059a97c8d00007b637c8400005651d02f000076b8a9750000531a1b9a0000723b2b6900005000ecb400006de945bb00004d05e100000069c156b200004a26b5bc000065c1c54c00004763c4de000061e8fd74000044bacb6900005e3598ee0000422a5db800005aa6205b00003fb3afdc0000573936cb00003d549046000053edee2100003b0c37b0000050c23bae000038d91efd00004db54e59000036baf98c00004ac60859000034b18418000047f32c21000032b862390000453bb331000030d2b4fc0000429e959e00002f0202320000401ad06900002d3d5aa800003db0c5dd00002b8ed13e00003b5cc9e7000029efc8a90000391f605c0000286093c6000036f7c99c000026e064e3000034e4fba70000256e7a29000032e6448f0000240a577f000030fae0fd000022b3018400002f22161800002169019d00002d5b2fdb0000202b7c4200002ba5816d00001ef9c3aa00002a00609100001dd258440000286b2d8f00001cb6ff76000026e54b1000001ba5c95b0000256e2ab600001a9f3b800000240539b5000019a1a905000022a9ee8b000018ad80a40000215bc487000017c30d740000201a4344000016e119d000001ee505ac00001606bfe700001dbb53fe00001535a51e00001c9ce1320000146c56d700001b894122000013aa730b00001a800a9c000012eff55e00001980d8e50000123c1ce90000188b4ea70000118f1f780000179f10e5000010e86d28000016bbb32600001045f60e000015e0eacb00000faba1380000150e649e00000f16f76900001443d0e400000e87f05400001380e19c00000dfe3a3f000012c54d3e00000d799b6100001211327300000cf9b215000011637c1400000c7ea84b000010bc533700000c07f07b0000101b768900000b960b4300000f80ac3700000b284cc700000eebb7c700000abec1d700000e5c63e200000a58785700000dd27341000009f6960500000d4db5d1000009981a9400000ccdf89a0000093d4de200000c531a66000008e5c3de00000bdcce4100000891b02600000b6af8e7000008408ca900000afd6a3e000007f27fd100000a93fb94000007a7714a00000a2e89df0000075f1e8a000009cce47d0000071971540000096eec1b000006d63757000009147d17000006959b20000008bd74e10000065671a600000869b2e30000061aa2fc000008191795000005e108ca000007cb83ff000005a98e8200000780db36000005741b1300000739008a000005407f44000006f3d9c80000050ef8df000006b14dac000004deda86000006714066000004b0e589000006339b1a00000484b4f5000005f846ee0000045a2753000005bf4e080000043124d40000058858a300000409973c00000553724e000003e38669000005208f11000003bed398000004ef8e250000039b9585000004c063ed00000379a0950000049300ff00000358ec43000004674fe20000033948d60000043d42310000031af07700000414c88a000002fdaf3b000003edd336000002e1806c000003c85418000002c66438000003a43c99000002ac494e000003817f6400000292db61000003600f720000027a81c00000033fe01000000263353100000320e63a0000024cc0d1000003031498000002372809000002e660ef000002225d8a000002cac07f0000020e45f7000002b028ed000001fafbd8000002968fc9000001e866970000027debf7000001d67b350000026633fe000001c53a300000024f5f16000001b492f80000023964fd000001a491560000022440c60000019527a40000020fe323000001864ec9000001fc48af00000178040f000001e9747b0000016a4296000001d749770000015cfd85000001c5cbfc000001503ab6000001b4f5e200000143f061000001a4c09e00000138057f0000019526c40000012c9c490000018621950000012196b500000177abac00000117041600000169c07c0000010caf380000015c59c800000102e1900000014f730b000000f96fad000001430793000000f04852000001371285000000e77c200000012b8fb3000000df0991000001207aad000000d6e7cb00000115cf54000000cf0f900000010b89b3000000c7843500000101a687000000c03e65000000f8226a000000b93d8e000000eef7a4000000b27e3b000000e6243b000000abff9d000000dda4d4000000a5b75b000000d576790000009fa5b2000000cd964100000099d814000000c600c4000000944169000000beb36e0000008ed261000000b7ab9a00000089a24c000000b0e69a000000849c11000000aa65b00000007fc929000000a41f2f0000007b23ba0000009e141f00000076ac31000000984273000000724dce00000092a80c0000006e280d0000008d42f50000006a299e00000088112e000000664fee0000008310cd000000629b930000007e3fd40000005f062d000000799c740000005b93ce00000075251c00000058433000000070d8b50000005505000000006cb4b200000051f17700000068b7bb0000004ef97200000064e0b20000004c1a3f000000612de8000000495ac40000005d9e1900000046b4db0000005a300200000044261600000056e28100000041b0b400000053b4580000003f50a500000050a4210000003d078e0000004db0fa0000003ad3b50000004ad9b000000038b214000000481d5700000036a62a000000457ade00000034aba400000042f17200000032bcbf00000040813400000030e8870000003e26990000002f26170000003be2210000002d70a400000039b35b0000002bcbaa0000003799370000002a385900000035929800000028b37c000000339f21000000273d9d00000031be2200000025d4080000002feef70000002477cb0000002e30730000002328ba0000002c82c600000021e3b10000002ae4bc00000020ac800000002955d30000001f7f8e00000027d5d60000001e5ee00000002663c00000001d485700000024ff5b0000001c3c1000000023a81f0000001b39aa000000225d600000001a4025000000211ebf000000194c880000001febf20000001864ce0000001ec44300000017827c0000001da77200000016ab220000001c951600000015dc560000001b8cd20000001513cb0000001a8eba0000001452ee00000019994300000013995400000018ace400000012e6c500000017c93d000000123a3f00000016edc900000011947f000000161a5800000010f3f2000000154ea3000000105a06000000148a760000000fc51b00000013cd6c0000000f34b00000001317380000000eaabf0000001267bc0000000e249100000011be990000000da47e000000111b970000000d278d000000107e820000000cb0af0000000fe71c0000000c3d2f0000000f555d0000000bce710000000ec8cd0000000b61b60000000e41880000000afaad0000000dbf010000000a97510000000d41500000000a37c90000000cc82e00000009dbe20000000c536f0000000982df0000000be2dd000000092c9d0000000b767400000008d9dd0000000b0e29000000088a270000000aa94a000000083c260000000a484700000007f1fc00000009eac300000007aa9600000009908b0000000765c700000009398b00000007234f00000008e5c900000006e34b00000008950800000006a5b0000000084736000000066a3a00000007fc4200000006309300000007b3e600000005f93a000000076e3800000005c259000000072afb000000058eec00000006ea3d000000055d3f00000006abaf000000052d07000000066f8d00000004fed800000006356100000004d22600000005fd8a00000004a74900000005c77f000000047de300000005938700000004564100000005617b000000042fce00000005310c000000040abd00000005028f00000003e70f00000004d5bd00000003c49400000004aa5100000003a31000000004808a0000000382d700000004584e0000000363df00000004316700000003461c000000040bf900000003295b00000003e7d1000000030dc700000003c4ec00000002f22800000003a36f00000002d84600000003830300000002bf5c0000000363b100000002a73e0000000345810000000290180000000328660000000279b7000000030c660000000263e400000002f148000000024f4800000002d746000000023b4000000002be0d00000002280900000002a5b200000002156f000000028e590000000203600000000277b100000001f1cf00000002620900000001e131000000024ce900000001d0bb0000000238a700000001c11e00000002251700000001b20100000002122a00000001a36600000002000900000001950c00000001ee7c00000001875c00000001dd6a000000017a5b00000001cd04000000016d9200000001bd4a00000001617c00000001ae120000000155bd000000019f3b000000014a79000000019107000000013f7b00000001836300000001350c000000017622000000012ad50000000169660000000120e4000000015d2b000000011770000000015149000000010e3a0000000145cb000000010570000000013abb00000000fcf000000001301500000000f4ac0000000125d700000000ecab000000011bcf00000000e4eb00000001123c00000000dd5a00000001090b00000000d61d00000001000a00000000cf1b00000000f75c00000000c88400000000eeef00000000c1e200000000e6cd00000000bba600000000def000000000b59c00000000d75e00000000afb800000000d02700000000aa1900000000c91000000000a4a700000000c252000000009f6b00000000bbc1000000009a6700000000b58800000000957300000000af760000000090bb00000000a9a2000000008c2c00000000a4030000000087c1000000009e95000000008365000000009962000000007f2700000000945b000000007b2e000000008f7c00000000774c000000008ad900000000739100000000865c000000006fd30000000081ff000000006c4c000000007dc70000000068d30000000079ad0000000065930000000075bc0000000062660000000071dc000000005f4d000000006e33000000005c5b000000006a9300000000597a0000000067150000000056b50000000063ca0000000053fd000000006098000000005170000000005d78000000004edf000000005a81000000004c7f000000005798000000004a300000000054de0000000047e30000000052300000000045c4000000004f930000000043af000000004d190000000041a5000000004ab3000000003fa9000000004850000000003db8000000004618000000003be00000000043ed000000003a250000000041df000000003863000000003fd30000000036be000000003dd1000000003530000000003bf00000000033a0000000003a2600000000322000000000385f0000000030a40000000036a8000000002f3e00000000350b000000002dec000000003372000000002c9c0000000031ed000000002b59000000003073000000002a23000000002f070000000028e8000000002da80000000027d1000000002c540000000026b1000000002b0a0000000025910000000029c500000000247c00000000289400000000237200000000276400000000227100000000264300000000217200000000252700000000206c000000002408000000001f810000000022f2000000001e950000000021e3000000001dc10000000020f6000000001cf2000000001ff3000000001c26000000001f03000000001b5e000000001e1a000000001a97000000001d440000000019e9000000001c69000000001934000000001b9f000000001887000000001ad10000000017db000000001a1000000000173b0000000019530000000016930000000018a30000000015ef0000000017f70000000015630000000017510000000014ce0000000016a40000000014450000000015f60000000013bc0000000015660000000013380000000014ce0000000012bd00000000143e0000000012470000000013b60000000011c20000000013280000000011450000000012a80000000010e200000000122b0000000010750000000011a9000000001012000000001131000000000fa20000000010c3000000000f44000000001058000000000eef000000000fe4000000000e95000000000f7a000000000e34000000000f1a000000000dda000000000ec2000000000d87000000000e62000000000d34000000000e0c000000000cef000000000da9000000000ca1000000000d54000000000c4a000000000d02000000000bf9000000000cb6000000000ba4000000000c60000000000b57000000000c09000000000b0f000000000bba000000000ace000000000b5f000000000a86000000000b14000000000a4e000000000ad2000000000a0e000000000a870000000009ce000000000a4e000000000992000000000a0c00000000095f0000000009c80000000009280000000009890000000008f70000000009500000000008c000000000091e0000000008920000000008e70000000008660000000008af00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify50 : check (it pt36 14) pt50 = true := by decide +kernel
theorem sound50 : Sound pt50 := transfer sound36 14 verify50

def pt65 : State := ⟨65, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x7846208bc000503a4824c00073b093a4a0004d36dfaf60006f47dbf460004a4fbed4a0006b0a42e6e0004784759a300066f69042300044d1e27a7000630a4cc2d000423ca5bff0005f44640e90003fc0011340005ba3679c80003d5b82b340005825dc7370003b0dd336f00054ca6a24f00038d675320000518fd08a900036b3381b40004e74bf12600034a0b7cc70004b78085fd00032a5a71f4000489884f0800030bf5f41f00045d510e9a0002eeb25772000432c9ca9c0002d28bb5a3000409e1fd500002b76611e70003e289be1700029d48c2e40003bcb1bff70002842d78c30003984b697f00026c068eaf0003754925c9000254c58ae00003539c0c3900023e63b74800033337be9f000228d83cd90003140fb8660002142084190002f618ea5e0002003018e40002d94570d10001ed0076250002bd8b50170001da8607f70002a2edd7070001c8aaf53b00028945f8790001b78ef2470002709870f80001a7159cc7000258dbaa1800019738dd6d00024206b39e000187f85d9800022c103eef0001794cd455000216eff64200016b230d2f000202a001a600015d8a58a80001ef13ad150001506f5b190001dc461ca2000143d28ab70001ca2fcefe000137b3cd6d0001b8c9d82700012c0b42060001a80d7bc5000120ccbe5d000197f43ff8000115e3596c00018877edd500010b7f329d000179928b740001017e244000016b3e48640000f7dd013000015d759ffc0000ee9902ab000150337d7b0000e5ad8b0a00014372434b0000dd1555580001372d46410000d4d281e900012b5fc6680000ccde1eed00012005384d0000c533e4b400011519a5d40000bdcc61e600010a97f6240000b6b508c60001007c94af0000afe0faf50000f6c392860000a94a8e7f0000ed6935080000a2f633290000e469f16800009cddfcb00000dbc223d600009702c0bb0000d36e9bf10000915c834e0000cb6c071300008befe3c40000c3b758cd000086b6fb270000bc4da0c4000081b03aff0000b52c056f00007cd9d0e10000ae5440d700007830f6fd0000a7ba846a000073b47cf00000a160fb7e00006f6407e400009b4528d500006b3c366c00009564b9150000673c4bdf00008fbd676200006361a25200008a4d086100005fa2f373000085119c9e00005c12229400008008ee66000058a4106800007b312a1400005556a00300007688721b00005223263e0000720cfd0100004f11cd2400006dbd0ec800004c1da15b000069972d11000049475ad000006599662b0000468ccd83000061c269da000043ec3dc800005e10a93500004164d2d100005a82cb2700003ef59ead000057176a2600003c9d6b04000053cd343600003a5c10c3000050a2ec1d0000382fd48100004d975a7800003618e09d00004aa94c7a000034158d3f000047d7b12800003224c676000045216ba90000304776e800004285729200002e7bdde70000400310d700002cc1a0c900003d98b8ed00002b1768d400003b45cbdc0000297d11a2000039097060000027f25428000036e2b50200002673ed86000034d0d23c000025043c4b000032d2ff23000023a45599000030e876c50000224d9cc900002f1184a100002107a8a300002d4b5ca600001fcd651600002b96637500001e9f1a76000029f2076f00001d7c2bea0000285d7e5f00001c640790000026d8408100001b5640c400002561b98400001a523ef9000023f95b4d000019584cee0000229e9cea00001867d1ad00002150faa3000017803ced0000200ff344000016a072bb00001edb0d13000015c9caef00001db1d086000014fac0f300001c93d14300001433d4f200001b809f7000001373b94100001a77d28c000012bab29f00001979059a000012090f0b00001883dd060000115dd427000017980bc7000010b854ba000016b5063400001019d4c1000015da91bf00000f8145ac000015085bb700000eee4f0c0000143e148d00000e60f65d0000137b6f1c00000dd8a124000012c0249a00000d5578be0000120befde00000cd717c20000115e7e3800000c5be240000010b796c000000be6e20c00001016fa3c00000b762c3100000f7c6c0e00000b09b43c00000ee7b09000000aa1462b00000e58901900000a3cb61100000dcf21de000009dbad5d00000d4a92dc0000097e5bbb00000ccb023d000009244fbf00000c503e66000008cdedb100000bda1b6a0000087aadc000000b686b0e0000082a9c9600000afb04b5000007dd023b00000a91b9fe00000792b66a00000a2c65b50000074b087c000009cae1cc0000070624b40000096d146f000006c3b4ab00000912c33500000683e68f000008bbd94800000646544b00000868320f0000060b135200000817b020000005d21b11000007ca38c70000059b35510000077fa6df0000056652a300000737e28a000005334972000006f2d0c2000005023a82000006b05714000004d2475a000006705cf0000004a4d8f400000632c9dd000004791d2d000005f7869d0000044efaac000005be7d1b000004266493000005879766000003ff326800000552c18f000003d9937f0000051fe84c000003b50686000004eef696000003921d5a000004bfdaa9000003708ba10000049283830000035038c000000466f8bd000003310f520000043cf7320000031301ee000004148816000002f61542000003eda202000002da2ff6000003c82bf9000002bf68df000003a41d46000002a5999f000003816a120000028cbeb700000360021400000274b2b30000033fda2c0000025da22000000320e6d000000247648b000003031ba600000231f800000002e66e730000021d5cbb000002cad3bf000002098327000002b04166000001f62d5f00000296ad80000001e3a9720000027e0e88000001d1f01f000002665bc1000001c0dd420000024f8b2c000001b06fa7000002399525000001a09ff800000224714f0000019156d10000021017b900000182aa4f000001fc807c000001748662000001e9a49f00000166e42c000001d77d1a00000159c426000001c602d60000014d177c000001b52ff000000140e95f000001a50057000001352dee00000195688200000129e0a30000018665c60000011eff5900000177faa20000011487370000016a10d30000010a6d080000015cab8100000100b56d0000014fc62f000000f759f2000001435bee000000ee466200000137685f000000e596550000012be685000000dd310500000120d216000000d524110000011627d2000000cd45420000010be2b2000000c5cd3e00000101ffa9000000be9ad3000000f87ac3000000b7a134000000ef5064000000b0ed60000000e67d79000000aa7d27000000ddfe71000000a44aa5000000d5d0410000009e4f79000000cdeff9000000988f9d000000c65afb00000093042f000000bf0eb40000008dad93000000b806e000000088887d000000b141dc00000083948f000000aabd090000007ec99e000000a4764e0000007a290f0000009e6b5e00000075bc8b0000009899a200000071795300000092ff1d0000006d54a60000008d99d9000000695f7100000088679c000000658aa40000008369a400000061dc870000007e985c0000005e517c00000079f4730000005ae8fa000000757c7700000057935e000000712ef60000005468860000006d0a2d000000515c29000000690cb70000004e6be200000065352d0000004b97e10000006181e100000048db750000005df17000000046395e0000005a82c700000043b18800000057351600000041374c00000054064a0000003eddb300000050f5590000003c98ea0000004e018b0000003a67280000004b298c000000384d77000000486c6b00000036479300000045c90a0000003452e5000000433eaf0000003271ed00000040cc3000000030a0ef0000003e70d30000002ee1bc0000003c2bc70000002d329f00000039fc100000002b917300000037e0fd0000002a00fb00000035d9d1000000287da600000033e5b800000027031f00000032052b000000259d430000003035070000002444a30000002e75e100000022f65a0000002cc76600000021b4580000002b28d0000000207fcc00000029992d0000001f56560000002818360000001e385700000026a56b0000001d23bf00000025403d0000001c191b00000023e7d80000001b189f000000229c6e0000001a1fd5000000215d100000001931cf00000020294f000000184b6b0000001f00e7000000176e450000001de3460000001698da0000001cd02300000015cb690000001bc70d0000001505790000001ac79300000014464500000019d173000000138b6500000018e46a00000012d9e500000017ffea000000122c3f0000001723ba00000011874d000000164fa300000010e8be00000015833a000000104ed100000014bebd0000000fbad40000001400ab0000000f2c650000001349b90000000ea3440000001299830000000e1efb00000011ef920000000d9fb9000000114be30000000d247800000010ae1d0000000cae410000001016050000000c3bd40000000f838f0000000bccdb0000000ef65a0000000b62e30000000e6e470000000afbb60000000deb200000000a992d0000000d6c840000000a39160000000cf2bd00000009dd960000000c7d360000000984db0000000c0c01000000092fa20000000b9ee400000008dbec0000000b35cf000000088c950000000ad0560000000840020000000a6e9e00000007f6990000000a108100000007afcd00000009b5bf000000076b16000000095e2a0000000728ab0000000909c700000006e8c900000008b89500000006ab3e000000086a15000000066f04000000081e8b0000000635bd00000007d59c00000005fe9b000000078f5000000005c966000000074b72000000059602000000070a1500000005648d00000006cb120000000534ee000000068e630000000507070000000653ed00000004da7d000000061b6f00000004afbd00000005e4e100000004856700000005b065000000045db0000000057db7000000043761000000054cd5000000041230000000051dd400000003ee9b00000004f04700000003cc0a00000004c48b00000003aaeb000000049a43000000038ae900000004717c000000036c2d000000044a5e000000034e7300000004243e0000000331a400000003ffc90000000315ff00000003dc8f00000002fb2600000003ba8100000002e1270000000399b600000002c822000000037a0300000002b011000000035b690000000298ea000000033dec00000002828b000000032184000000026d1e0000000305fe0000000257bf00000002eb8e0000000243a500000002d21b00000002306a00000002b962000000021dc500000002a181000000020be5000000028a8200000001fa7000000002745a00000001e962000000025eee00000001d94f000000024a5900000001c99900000002365000000001ba7c00000002232a00000001abd20000000210ba000000019da300000001feb4000000018fda00000001ed820000000182c400000001dcb60000000175ed00000001cc9e0000000169d100000001bd0b000000015e0500000001adec00000001528f000000019f7d00000001475b00000001918d000000013cb80000000183f500000001328c0000000176e8000000012885000000016a76000000011f13000000015e5e0000000115f0000000015291000000010d30000000014739000000010495000000013c5a00000000fc5d0000000131d100000000f44400000001278a00000000ec5d000000011db500000000e4cb00000001143e00000000dd68000000010b1500000000d66200000001022800000000cfad00000000f98c00000000c91a00000000f14200000000c2c100000000e91c00000000bc9800000000e14500000000b69e00000000d9c800000000b0eb00000000d27900000000ab5300000000cb7f00000000a61100000000c4b700000000a0d400000000be2b000000009be100000000b7e800000000970d00000000b1ef00000000925b00000000ac1f000000008ddd00000000a67e00000000898c00000000a12800000000856b000000009bf30000000081650000000096fe000000007d62000000009226000000007987000000008d840000000075d300000000890800000000722e0000000084c2000000006e9000000000809a000000006b0f000000007c7d0000000067d30000000078880000000064a80000000074c400000000619a000000007106000000005e90000000006d6c000000005bc30000000069ef0000000059000000000066980000000056610000000063630000000053d200000000603b000000005154000000005d42000000004ef2000000005a67000000004c9400000000579b000000004a590000000054f000000000482b00000000525c000000004618000000004fd8000000004402000000004d69000000004219000000004b0d0000000040300000000048e2000000003e480000000046b2000000003c8d000000004495000000003add00000000429700000000392c00000000409d00000000378d000000003ea00000000035fb000000003cd300000000347b000000003b1100000000331700000000395a0000000031ac0000000037b1000000003056000000003613000000002f0e000000003488000000002dc8000000003317000000002c910000000031a9000000002b59000000003042000000002a2f000000002eec00000000290f000000002da60000000027ef000000002c6b0000000026e0000000002b2f0000000025df000000002a000000000024cf0000000028d50000000023d20000000027b40000000022d000000000269e0000000021d300000000258f0000000020e400000000248400000000200000000000236f000000001f2100000000226e000000001e4b000000002177000000001d70000000002082000000001caa000000001f90000000001be9000000001eaa000000001b31000000001de4000000001a84000000001d080000000019d9000000001c44000000001935000000001b8000000000188c000000001acb0000000017f3000000001a1100000000175700000000196c0000000016be0000000018be00000000162000000000181700000000158f0000000017710000000014fd0000000016d80000000014750000000016390000000014000000000015a100000000138700000000150c00000000131700000000147a00000000129e0000000014030000000012230000000013870000000011aa0000000013100000000011450000000012990000000010dd00000000121400000000107400000000119700000000101b00000000112f000000000fb20000000010c9000000000f5a000000001063000000000f07000000000ffe000000000eba000000000f95000000000e6c000000000f3a000000000e1b000000000eea000000000dbc000000000e93000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify65 : check (it pt50 15) pt65 = true := by decide +kernel
theorem sound65 : Sound pt65 := transfer sound50 15 verify65

def pt80 : State := ⟨80, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x61c5f0bc500040cff6b720005e0c85ae50003e61324bd0005a7781e9b0003c0957dc200057058168800039c7f27a800053b586f2e000379a727ee00050859200f0003584a6b670004d74c26530003382a2d2c0004a81ee95f00031941b2e500047abe30580002fb80858400044f1880e10002dedf6b9e0004251d9dce0002c341ada30003fcbc749b0002a87bfb5b0003d5e5bb1900028ee423520003b08a73b300027659ccde00038c9bcfa300025eb8254600036a0c0636000247fcd347000348cdad3f000232108030000328d3dbb400021cf930f500030a122587000208b26ed40002ec7cb1080001f5312f980002d00876ce0001e26924ba0002b4a95d210001d055865d00029a5558860001beee5964000281023f300001ae321bcd000268a7177200019e173dfd00025138999900018e97f67400023aaeab3100017faaada70002250bff010001713dcc0700021030d9780001636b2f380001fc21150f0001561c512a0001e8d4e9ef0001494b9d1e0001d645161200013cf944010001c46a0aa20001311ef6ea0001b33d0275000125ad0d770001a2b9401200011ab0d381000192d470c20001101a14740001838aa2f8000105e904a2000174d5be960000fc1d9c3c000166b024c70000f2b1a693000159145d420000e99b9af200014bfd254c0000e0ca3fe500013f6571420000d86484c300013348658d0000d04e86da000127a149f40000c885df1800011c6ba2e90000c108d5bd000111a3502d0000b9d3261900010743c1f50000b2e0d41e0000fd492d5c0000ac3358180000f3afb6840000a5c4ffa60000ea73ac7400009f92e1370000e191d7b600009996a1a60000d9061426000093db08180000d0cd794400008e55e4b00000c8e4d5180000890226d20000c1491fef000083e42a700000b9f7792700007ef6c1f00000b2eceb9100007a3a9bf30000ac26e043000075a918e40000a5a2a3f600007146110800009f5dbca500006d0d0f0400009955c6e7000068fc7d230000938871dd000065130dbe00008df726680000614e5a820000889849aa00005dad60ed0000836da04100005a302d6900007e752483000056d3cf35000079acf27a000053979e2100007513320a000050797986000070a61ff600004d71eeaf00006c641d0500004a8f96cd0000684b5d00000047c952f90000645a63f40000451d60010000608fade80000428667ca00005ce9c6c40000400aece80000596745f600003da72cc200005606f81d00003b5b8a84000052c7486c000039265dbb00004fa725b5000037061c6800004ca54bbf000034fa2f72000049c0a1b500003301eb1d000046f805920000311c34010000444a642800002f490079000041b6bbd400002d86b96500003f3c0f4d00002bd5cdf100003cd9656900002a34c04900003a8ddfca000028a2b189000038589751000027204fa400003638b40a000025ac396e0000342da2ea0000244645720000323620a1000022ed3d3100003051aba0000021a1140600002e7f93b4000020617a3700002cbf145500001f2bdaa500002b0f8b3c00001e022e1600002970550800001ce54125000027e0d19c00001bcfc516000026613edc00001ac7c2c0000024ef557e000019c94d030000238b67ee000018d4861100002234ffca000017e8ef20000020eb787000001706079100001fae637c0000162b7e2700001e7d486c00001558eb1b00001d57b3960000148e766400001c3d35b5000013cbaefd00001b2d638400001310091700001a27d4110000125ac25d0000192c243a000011acdffe00001839f2c300001105230700001750e7a300001063f47a00001670a7ec00000fc8498700001598de6600000f326199000014c9391700000ea27476000014016d4c00000e17b021000013413c9200000d918f7f00001288350a00000d111d18000011d6275e00000c957d260000112ad01500000c1e616100001085ee5300000babce8b00000fe7437000000b3d4abb00000f4e960000000ad2fd5800000ebbad8f00000a6c8e1d00000e2e46f300000a08a99100000da633a9000009a9ca9400000d2340710000094e6c3100000ca53be7000008f67cfa00000c2bf5a1000008a1d0bc00000bb7401400000850418400000b472e6e00000801928c00000adb14c2000007b5e7db00000a730c6b0000076ce11c00000a0eed0700000726d09b000009ae930b000006e349cd00000951d8a5000006a25ad8000008f89cdb000006636a73000008a2b9b7000006272491000008501124000005ecfbfd00000800842c000005b51aec000007b3fdeb0000057f363b0000076a4e7f0000054b70550000072365200000051978cf000006df23dd000004e966320000069d72ff000004bb2d670000065e3caf0000048ea0d200000621629100000463b1e5000005e6d14f0000043a47ca000005ae72fa0000041277e0000005783207000003eb8c3e00000543fa51000003c6aac600000511b81b000003a329cd000004e1582400000380f6e3000004b2c8ee00000360043100000485f81a0000034031070000045ad5de00000321a52700000431522a00000303f946000004095be2000002e7a135000003e2e4c5000002cc5e9a000003bddee6000002b21eb50000039a507500000298d1f2000003780283000002806b7400000356fcca00000268ed430000033737ad000002524402000003189e960000023c8583000002fb2a8e000002278f09000002ded20a000002135dc1000002c387b6000001ffd42e000002a94257000001ed17fc0000028ff8a6000001db062600000277a08e000001c99d430000026031c3000001b8de1900000249a2f7000001a8bd6300000233ebe50000019907110000021f044f00000189fa2c0000020ae4b70000017b9119000001f785d70000016db111000001e4df7e0000016056aa000001d2eb7f000001537c01000001c1a314000001470e70000001b0ffba0000013b20f7000001a0faf90000012fa1d3000001918f31000001248af600000182b6aa00000119de93000001746b8d0000010f900c00000166a8ff00000105a786000001596bc4000000fc1bea0000014caa7d000000f2eb1d0000014062ff000000ea11a4000001349733000000e18d12000001293523000000d954c90000011e3f2a000000d16d3a00000113b1a2000000c9d0830000010988cb000000c26ce6000000ffc0c1000000bb5ab7000000f655b9000000b485ca000000ed43fa000000adf866000000e4890d000000a78fbc000000dc20a7000000a17b2a000000d408690000009b9f45000000cc3d1e00000095f1ac000000c4bbd6000000907c00000000bd81e00000008b3e46000000b68c9d0000008632cf000000afd96400000081538a000000a965d40000007ca492000000a32fc30000007821040000009d352800000073c84500000097727c0000006f974d00000091e6640000006b8f2b0000008c8eb400000067a8180000008769f800000063e34900000082761100000060486f0000007db0c80000005ccfa30000007918af000000596f3a00000074ac1200000056350600000070693c0000005315df0000006c512c000000501607000000685dbf0000004d328e000000648f530000004a6b1d00000060e4b500000047b31a0000005d5cf7000000451e0900000059f67e00000042a14300000056b03a000000403c040000005388e50000003deda7000000507f620000003bb2030000004d9250000000398c0b0000004ac0f4000000377b5b000000480a810000003575c5000000456d6d000000338a8f00000042e8a400000031b082000000407bb30000002fe5fc0000003e25a20000002e2ef40000003be5ae0000002c887c00000039ba960000002aeff100000037a42700000029674700000035a10300000027eba700000033b108000000267e9800000031d366000000251e8800000030070e00000023c9bf0000002e4b9900000022831c0000002ca0a00000002146d40000002b05190000002011730000002979c20000001eed6800000027fbb10000001dd3e2000000268ba70000001cc25d0000002529520000001bbb5000000023d3cd0000001abf4d000000228ab500000019cc24000000214d9a00000018e267000000201c140000001800600000001ef5ae0000001726240000001dd9de00000016547b0000001cc8b000000015890d0000001bc14100000014c61f0000001ac36b0000001409af00000019cede0000001354bb00000018e32e00000012a5ea00000018001e00000011fdd2000000172567000000115bd300000016526100000010bf0800000015870a00000010260400000014c3490000000f94a800000014068a0000000f06050000001350870000000e7f1e00000012a1490000000dfd4500000011f8530000000d7ee60000001155c60000000d05a300000010b88b0000000c90d90000001021390000000c20560000000f8f640000000bb3cc0000000f02c60000000b4b590000000e7b290000000ae6150000000df87a0000000a85340000000d7a770000000a27020000000d011500000009cbea0000000c8c0b0000000974e20000000c1b5100000009200d0000000bae8400000008cf240000000b457700000008801f0000000ae0740000000834fc0000000a7efa00000007ec030000000a20ea00000007a5d500000009c6500000000760ec000000096ef7000000071f9f000000091ab200000006e08200000008c95400000006a3fa000000087b3f00000006699d000000082fbd0000000630e100000007e6de00000005fa1a00000007a09200000005c54d000000075cfb0000000592ab000000071ba70000000560ee00000006dcb00000000531a1000000069fe300000005042700000006654500000004d84f000000062cb000000004adea00000005f62800000004852d00000005c18e000000045dfb000000058ef000000004382e000000055e1b000000041377000000052ee500000003f04e00000005016000000003cd4d00000004d58300000003ac9d00000004ab14000000038cfa000000048236000000036e27000000045ad70000000350b60000000434ae00000003340a0000000410030000000318a200000003ec8f00000002fe0800000003ca5500000002e47f00000003a98400000002cbf400000003898700000002b412000000036ae8000000029d0b000000034d450000000286c600000003309c00000002713200000003150e000000025c7b00000002fa520000000248a300000002e0a500000002358000000002c7e400000002230900000002afd90000000211590000000298a600000001ff9700000002824900000001eece000000026cc600000001dec40000000257e100000001cf260000000243bc00000001c01100000002305400000001b15e000000021da700000001a311000000020b8a00000001959400000001fa1300000001886c00000001e912000000017bcc00000001d8d0000000016fa700000001c91e0000000163e100000001b9c300000001586c00000001ab22000000014d77000000019cdb0000000142c6000000018f340000000138a00000000181f4000000012ebf00000001751b00000001253a0000000168f7000000011bdd000000015d2f000000011303000000015191000000010a9e00000001466e00000001023e000000013bc800000000fa3e00000001317400000000f26f00000001276400000000eade000000011dac00000000e37600000001145c00000000dc79000000010b6100000000d59c00000001029500000000cef700000000fa1b00000000c89d00000000f1dd00000000c25c00000000e9d300000000bc5f00000000e1ff00000000b6b400000000da8e00000000b12900000000d35d00000000abc900000000cc6400000000a68800000000c5b400000000a17200000000bf46000000009c9d00000000b90a0000000097d700000000b32e00000000935f00000000ad78000000008ee200000000a7e0000000008abe00000000a28b0000000086ae000000009d780000000082ab000000009888000000007ecb0000000093be000000007aff000000008f29000000007754000000008ac80000000073c70000000086a000000000704300000000827d000000006ce2000000007e790000000069a3000000007a8b0000000066710000000076bf00000000634b000000007311000000006049000000006f7d000000005d86000000006c05000000005ada0000000068b700000000584400000000656f00000000559e00000000624d00000000532d000000005f510000000050cb000000005c7d000000004e890000000059c7000000004c50000000005714000000004a2700000000547e000000004818000000005202000000004611000000004f96000000004423000000004d48000000004243000000004b0d00000000406e0000000048e2000000003e8c0000000046c8000000003ce00000000044c0000000003b360000000042dd00000000398d0000000040fa00000000380f000000003f100000000036a0000000003d4e00000000352d000000003b940000000033bd0000000039da00000000325d00000000384d00000000310c0000000036cc000000002fd4000000003556000000002ea10000000033de000000002d80000000003271000000002c62000000003117000000002b3a000000002fd4000000002a1b000000002e9e0000000028ff000000002d6e0000000027f5000000002c450000000026f4000000002b180000000025e90000000029f70000000024e70000000028dd0000000023ef0000000027cd0000000022f50000000026bd00000000220f0000000025b10000000021270000000024a70000000020390000000023a3000000001f5b0000000022b0000000001e8d0000000021b4000000001dc20000000020cc000000001cfb000000001fe5000000001c39000000001f03000000001b8f000000001e26000000001ad9000000001d57000000001a2a000000001c9d000000001990000000001bdf0000000018f6000000001b30000000001865000000001a740000000017cb0000000019cc00000000174800000000192a0000000016b200000000189200000000161f0000000017f900000000158d0000000017680000000015080000000016cc00000000149200000000163500000000141a0000000015a30000000013b200000000151a00000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify80 : check (it pt65 15) pt80 = true := by decide +kernel
theorem sound80 : Sound pt80 := transfer sound65 15 verify80

def pt95 : State := ⟨95, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x5306936c200036b66023e0004fdd6552b00034a9030e10004cd318f3900032aefd6a400049e68079f00030c7e025f0004716c52db0002ef18ec720004462344be0002d2f292e100041c80fd390002b7d825ec0003f475b79c00029dc43e370003cdf12685000284a9a7c00003a8e4767f00026c815cc000038541e31e0002553409dc000362faf14700023e9d23bf00034202a9c20002290489780003224c55ec0002144f3d96000303cb65ef0002005de6e00002e67429c80001ed2f55040002ca3b40ef0001daaecc660002af15b7c80001c8e23120000294f905960001b7c5b38600027bdb1ca00001a74f8e9f000263b2a25a000197759f3100024c75534a00018833a76e0002361aaa56000179838cee0002209a08c600016b636c8400020bebd18600015dcb9b2b0001f8067279000150b67b3c0001e4e30ca20001441d0c340001d283ec5d000137efba2d0001c0ce214600012c44ba910001afc4f23e000121088e3f00019f61c67200011636f62c00018f9e750a00010bd01fbc00018074953e000101ce4399000171de67f70000f8249f63000163d7e8710000eede46e200015658541b0000e5edad780001495c527f0000dd527d8a00013cdeb8680000d50d7572000130dac0630000cd18d7240001254bc67f0000c56cd2c900011a2d54460000bdfa86a800010f7b21c00000b6e32d86000105310fc30000b00f38ca0000fb4b1ce10000a97c6cd90000f1c57b990000a3295a500000e89cabcc00009d1296490000dfccce4d00009734c3930000d752ab4f00009190db050000cf2afc6d00008c22548d0000c752a000000086e6a17c0000bfc6db2d000081d878d30000b8842a4c00007d00a7f80000b1881512000078570a5c0000aacfe5fe000073d709a30000a4590a5900006f847c0400009e21114900006b5acd440000982577bf0000675ac4d1000092640b5b0000637eca4300008cda815b00005fc9fd0300008786bf9900005c389c5700008266bf30000058c96da300007d7888970000557b491c000078bd4f7c0000524c1a950000742cea6900004f3b30a700006fc8db0000004c486de100006b8f698b0000497163cd0000677efb32000046b578d900006395ff640000441304d100005fd2f6e200004183977c00005c34817b00003f13971f000058b9183300003cbb421a0000555f789900003a793b7700005226597900003848e00f00004f0c7ea60000362fb42300004c10b6160000342a9c0f00004931fae800003239ebbb0000466ef5680000305c20fc000043c6bd8400002e900bb300004138404400002cd5223900003ec28ed000002b2adc1800003c64b327000029902a1100003a1dc372000028053363000037ece5040000268880c8000035d140c30000251a7852000033ca032c000023b9d02f000031d66f4d00002265e08e00002ff5c1140000211f280000002e2740d700001fe47d6e00002c6a71eb00001eb5c90900002abe41b100001d92048f0000292241f500001c790efe00002795dd5400001b6ac6fd000026186cc500001a64e65a000024a9666a000019691ed7000023483fa70000187818d8000021f4705a0000178d64c6000020ae2d94000016ae107000001f73870e000015d6c9d400001e44c33f00001507b5d100001d217d730000144069dc00001c092a0900001380712700001afb6af2000012c78745000019f7da28000012155c3c000018fe153d0000116a0e790000180dbd9d000010c53b1700001726781400001026763b00001647eb9c00000f8d109e00001571c41c00000ef9e7e2000014a3aea700000e6bf46b000013dd607d00000de38c3d0000131e8c9c00000d5fcd4a00001266ea8400000ce0ed7f000011b6346f00000c671c010000110c2ae300000bf1a6760000106898e700000b801a8600000fcb1dda00000b135eea00000f33913e00000aaab9ca00000ea1b9da00000a45df4100000e1560b9000009e4e1b400000d8e50710000098750a200000d0c58660000092d4d9500000c8f484e000008d6919c00000c16e77b00000881fd6d00000ba30e0d00000831a53000000b339094000007e4458c00000ac8453000000799cda300000a6102ba000007521827000009fda2500000070d035a0000099e347a000006ca5f3b0000094226d20000068a486d000008e98f400000064c6c18000008944b02000006111492000008423bfe000005d7e09c000007f3423f000005a0dd12000007a741950000056b8a750000075e19ee0000053879a800000717b1770000050731db000006d3ee27000004d7d95e00000692bdde000004aa305900000653f8390000047e4f13000006178ec800000453f7fc000005dd68250000042b3a24000005a57000000004040cd50000056f941e000003de4b4e0000053bba62000003b9e83e00000509d28100000396cd7f000004d9c9b4000003750f21000004ab8dae0000035412ee0000047f0d5a00000334ce420000045437fc00000316b73b0000042afcf1000002f9b9fe000004034d99000002ddca14000003dd1a41000002c2d044000003b85565000002a8eb0600000394f1800000028fc34800000372dff800000277ba88000003521485000002609e2b0000033283820000024a5aa200000314322600000234e697000002f6f1b60000022035ea000002dac89a0000020c47b7000002bfb0a2000001f90faa000002a59824000001e69df60000028c7948000001d4d45c000002744bd2000001c3b3b60000025d0464000001b3206b000002469b62000001a33a820000023108b900000193e5490000021c43c9000001851f6d00000208459e00000176e8cb000001f5064b000001693949000001e27eca0000015be400000001d0a8050000014f1de5000001bf7ba700000142e345000001aef377000001371d090000019f08ad0000012bc6850000018fb5b100000120dd7900000180f4d7000001164fbd00000172c0bc0000010c2ea90000016513dd000001026c0800000157e93b000000f900ee0000014b3c27000000eff1bf0000013f07ad000000e731a40000013347b8000000dec6f700000127f935000000d6ac200000011d1470000000cedd9d000001129775000000c758a40000010883e4000000c01d01000000feca7d000000b92124000000f56d44000000b269be000000ec691c000000abf25a000000e3bacb000000a5aa61000000db5ef50000009fa880000000d3528600000099da79000000cb923c000000944880000000c41be80000008ed67d000000bcec2a00000089ab32000000b600a200000084b012000000af56d50000007fdcba000000a8ec180000007b3864000000a2be2500000076c4360000009ccaf6000000727b060000009710080000006e567d000000918b680000006a5ba20000008c3b4d000000668521000000871dee00000062d30f00000082302e0000005f42a30000007d71080000005bd46c00000078de7e0000005882c900000074777f000000554e33000000703a49000000523cf10000006c24c20000004f48ed0000006835ea0000004c6902000000646c1000000049aa2e00000060c6040000004701f70000005d446f00000044743200000059e21700000041fe84000000569f500000003fa0c3000000537b3c0000003d505e0000005074ed0000003b1d580000004d8af400000038ff200000004abc6800000036f4cc00000048087c00000034fdac000000456df30000003316cc00000042ebd10000003141d90000004081330000002f7f980000003e2daf0000002dc6b30000003befd60000002c243600000039c6aa0000002a907e00000037b20e0000002909a200000035b0db0000002793b700000033c2bc000000262b8d00000031e65400000024cf72000000301b980000002380d30000002e6146000000223d490000002cb7570000002106330000002b1d350000001fd9d30000002991c70000001eb77c0000002814d20000001da0a600000026a5eb0000001c92f800000025444c0000001b8b1800000023f07a0000001a921600000022a81100000019a21f000000216b7d00000018b8a7000000203ac600000017d81d0000001f14f30000001700d80000001df9d90000001631490000001ce8e800000015697d0000001be1f600000014a8be0000001ae47c00000013ee2e00000019f01f000000133b270000001904c7000000128d570000001821d800000011e6ab0000001747300000001145b200000016745f00000010aaeb00000015a93500000010156f00000014e5610000000f85ab0000001428c60000000efafa0000001372cd0000000e74dc00000012c3470000000df213000000121a500000000d75a40000001177620000000cfb9800000010da450000000c881a0000001042ee0000000c18e60000000fb1080000000bac8c0000000f24930000000b44d20000000e9ca10000000ae0a80000000e19d10000000a80420000000d9bbb0000000a23270000000d220a00000009c9a00000000cacc30000000972b50000000c3bb4000000091fa30000000bce7f00000008cedf0000000b657d0000000880d80000000b00140000000836070000000a9e5d00000007ed230000000a402100000007a7b300000009e5180000000763c9000000098d7800000007232e0000000938f000000006e44f00000008e75d00000006a7ef0000000898bf000000066ca2000000084cc900000006347c0000000803ac00000005fe0d00000007bcf900000005c9f10000000779260000000597a600000007376f0000000566ce00000006f82000000005379c00000006baf7000000050a2400000006802300000004dea200000006475100000004b3c9000000061071000000048b2300000005db7b00000004642500000005a878000000043e6e000000057723000000041a0500000005479500000003f6e40000000519a600000003d52900000004ed8100000003b49d00000004c2e80000000394e30000000499ad00000003768e0000000471e0000000035845000000044b8b000000033be800000004266a00000003208f0000000402ab0000000305e900000003e03100000002ec6b00000003bec100000002d3af000000039ea600000002bbe4000000037f8b00000002a4cd00000003618b000000028eb90000000344a50000000279610000000328910000000264ca000000030db30000000250f800000002f3ae000000023dd200000002da95000000022b4600000002c25900000002196500000002aac500000002083600000002941c00000001f77c000000027e2e00000001e74d00000002690f00000001d7d20000000254a300000001c8510000000240f800000001b993000000022dee00000001ab6b000000021b8d000000019db50000000209c600000001909100000001f89b0000000183cd00000001e7f600000001775900000001d7e4000000016bbe00000001c86a00000001606600000001b94d00000001556000000001aad4000000014ab5000000019ceb00000001406f000000018f5600000001367f00000001825e000000012ce80000000175ac0000000123a30000000169bc000000011ac6000000015e0e00000001123800000001529b000000010a0f0000000147a20000000101e1000000013d2d00000000f9f50000000132e600000000f25c0000000128f200000000eacf000000011f5c00000000e3ab00000001161d00000000dcbd000000010d3800000000d60b0000000104a000000000cf9e00000000fc1f00000000c98100000000f3e500000000c36a00000000ebdd00000000bd6d00000000e41d00000000b7d600000000dca200000000b26100000000d56c00000000ad2600000000ce7500000000a80400000000c7cd00000000a30a00000000c166000000009e5a00000000bb200000000099bc00000000b55000000000952500000000afb70000000090d700000000aa25000000008ca000000000a4d80000000088ba000000009fcb0000000084d2000000009ae8000000008108000000009621000000007d3c00000000919b000000007993000000008d3800000000760600000000890a00000000727c000000008512000000006f19000000008111000000006bdf000000007d2f0000000068bc00000000796a0000000065ae0000000075ba0000000062b2000000007210000000005fc6000000006e91000000005cfc000000006b40000000005a6700000000680d0000000058030000000064e200000000558e0000000061d800000000532d000000005ede0000000050c8000000005c21000000004e90000000005991000000004c60000000005712000000004a5500000000548f000000004859000000005219000000004669000000004fc0000000004490000000004d7d0000000042c7000000004b450000000040fe000000004938000000003f2f000000004735000000003d88000000004545000000003bd400000000436b000000003a470000000041930000000038b9000000003fc200000000374c000000003e05000000003601000000003c4f0000000034b9000000003aad00000000336400000000390e00000000320900000000378e0000000030be000000003639000000002f920000000034e0000000002e7b00000000338b000000002d7a000000003229000000002c6c0000000030d0000000002b51000000002f9c000000002a38000000002e7b000000002924000000002d7700000000280f000000002c5a000000002714000000002b34000000002613000000002a180000000025080000000029020000000024140000000027ed0000000023350000000026ec0000000022410000000025dc0000000021640000000024d00000000020820000000023d5000000001fa30000000022ee000000001ee00000000021fc000000001e1500000000210f000000001d5900000000202a000000001c9d000000001f56000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify95 : check (it pt80 15) pt95 = true := by decide +kernel
theorem sound95 : Sound pt95 := transfer sound80 15 verify95

def pt110 : State := ⟨110, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x489d79bd50002f9493a8300045da1877d0002dcbeede10004331b38a60002c142696f00040a3433960002a6cc5fb70003e2e0c0d700028d3fc5700003bd092281000274c7ca4e000398a2f93400025d38dce8000375a07ed40002468e4075000353f3752b000230bbf7b00003338ee93d00021bbc2beb00031466d3950002077a9ceb0002f66e8dcd0001f3d7b8790002d99ac4010001e11192760002bde05b360001cf10bab20002a33459bc0001bdba8f910002898c893e0001ad0d6aaf000270def98500019cf7aae600025922190500018d7db0c20002424cb3c100017e9d510300022c56009c0001704d4ebc00021735d43b00016284deb7000202e3365800015540a6b30001ef56b5bb0001487b31cd0001dc88c98a00013c3301370001ca72cb81000130611d580001b90c5e2f00012500a93f0001a84f810100011a0bfcd10001983e379400010f751dd1000188c0f4420001054f8598000179da96470000fb8a408400016b85595c0000f221baa100015dbbdbff0000e915dfa60001507883fa0000e061acf2000143b64c230000d7fa427300013771b1590000cfe929b200012ba30b460000c8227e4d000120476dbe0000c0a62b660001155a54730000b974be0500010ad793a20000b2894f44000100bb1d7e0000abdce3a70000f7010b4b0000a5629fbb0000eda59f7f00009f37745d0000e4a53f8d00009946dee00000dbfc6b670000938f030f0000d3a7d04500008e0e666e0000cba45eef000088c25e920000c3eeb4e1000083a7c4bc0000bc84023800007ebf744c0000b5616a1300007a059efb0000ae842fa900007577fc180000a7e9f06a00007111e0f20000a18f995e00006cdb181200009b73024a000068cc7ca000009591cc92000064e21ddc00008fe9b8b80000611f366600008a78a45700005d7fcbc20000853c5cf900005a04b53100008032f77d000056a8ea7d00007b5a72730000536f2634000076b0f7bd0000505448d300007234c1bc00004d571c0100006de4181d00004a76a0ba000069c008bc000047b11d89000065c16f5400004505ee54000061e99dba00004274f9c100005e37138f00003ffc212500005aa869a800003d9ad6500000573c418f00003b4fc561000053f14c9a00003915354c000050c65661000036f5f53800004dba0932000034eb5dd000004acb4b40000032f42581000047f8fc780000310c4af70000454208ba00002f389d87000042a563fa00002d76682d000040222a3b00002bc5f49f00003db72ee500002a25f25b00003b63a70b00002895512e00003926a20d00002713a7e9000036ff4f59000025a0779a000034ecd7900000243acece000032ee6e55000022e2e31600003103544c00002197599000002f2acd80000020588ce900002d6420c800001f256ea500002baea90700001dfd5c6d00002a09bac100001ce0c52d00002874b52e00001bceb52e000026ef2b7000001ac70944000025782d16000019c8dd8d0000240f59f9000018d41e2c000022b42f76000017e8aa29000021661b3900001704862300002024a4d0000016292bd000001eef52d3000015572ae000001dc5ae6d0000148ab11a00001ca7e608000013c81bd300001b9447300000130c863700001a8b0faa000012581b390000198be77b000011aa73ac0000189654620000110329a8000017aa03fd000010620b60000016c69d1f00000fc6c62a000015ebc9ac00000f317dbc0000151936c900000ea1d6480000144e94d000000e1778070000138b95d300000d91c6a4000012cff02900000d11813b0000121b5b6500000c95c9840000116d95fb00000c1ee2a7000010c65ca700000bac083000001025701100000b3d70bb00000f8a92f800000ad33e8300000ef58e0100000a6cd65400000e6632ca00000a09dab900000ddc2ca6000009ab0c8400000d5758440000094fcfa800000cd7836c000008f7de0400000c5c7e31000008a34bef00000be619a200000851b49e00000b742b6600000803349f00000b068951000007b7937c00000a9d01690000076dd11900000a37711900000727be1d000009d5b245000006e4451c00000977a03b000006a351230000091d16f900000664c628000008c5f47900000628852800000872473c000005ee641e000008218eec000005b67b88000007d3deef0000058082a30000078918b10000054cbd3a0000074121f00000051ad5ef000006fbded3000004ead5e8000006b93699000004bc5033000006790cf20000048fc1cc0000063b4b7f00000464c0b6000005ffdb570000043b6f99000005c6acba0000041396100000058f9c47000003ed4c960000055a9d45000003c8593b000005279988000003a4cbe5000004f67f42000003829abe000004c73e6900000361a7c100000499c01700000341e6ca0000046df61800000323430d00000443cffa00000305d0460000041b3dc5000002e9060c000003f43038000002cdbb53000003ce98f8000002b377a3000003aa69610000029a29c10000038794ba00000281c6d2000003660cf30000026a396200000345c69c000002539dc900000326b57c0000023da6b000000308cd0000000228aac2000002ec0288000002147c52000002d04bb0000002010a38000002b5acee000001ee4dad0000029bfd98000001dc3bcc00000283432d000001cad3ae0000026b7848000001ba09bc000002548d5b000001a9ed470000023e7d650000019a63500000022941110000018b6ccb00000214ce9e0000017cf17e000002011f3a0000016f0cd3000001ee2bc300000161a7ce000001dbecda00000154bf63000001ca5c3f000001485509000001b972fc0000013c5f58000001a92b0a00000130b893000001997e2a000001258e860000018a66a70000011ade2a0000017bdf150000011093440000016de1d800000106a98a0000016069b9000000fd203d0000015371c4000000f3e61100000146f564000000eb0c480000013aefba000000e283ad0000012f5c5f000000da4769000001243709000000d25b02000001197bab000000cab42c0000010f2675000000c358350000010534e5000000bc41b9000000fba01c000000b56df7000000f26674000000aed9de000000e98953000000a88614000000e0fb51000000a26945000000d8be520000009c8952000000d0cf8c00000096e0f7000000c92bfb000000916276000000c1d0f10000008c2089000000babba6000000870c12000000b3e943000000822bf9000000ad57be0000007d6822000000a7043100000078e235000000a0ecb60000007486fd0000009b0ebe000000704d9f00000095685c0000006c3e1b0000008ff7360000006858170000008ab9c00000006497bd00000085adca00000060f73600000080d14b0000005d7b1a0000007c23220000005a1e7e00000077a17c00000056e24000000073499400000053c2b30000006f1ac300000050c1f10000006b13090000004dd9590000006731a00000004b0a7b0000006374f8000000485a520000005fdb2500000045c4120000005c6371000000433eeb000000590bfa00000040d70000000055d4520000003e828600000052bc870000003c45890000004fc04e0000003a1d650000004cdfc0000000380a550000004a1a430000003602ba000000476efc0000003414b100000044dc900000003238f1000000426249000000306f020000003fff6d0000002eb5c70000003db2e90000002d0a9d0000003b7bfb0000002b6f7900000039598800000029e463000000374ba10000002861dd0000003550af00000026f2870000003367e200000025906800000031914b0000002439440000002fcba500000022f17e0000002e170400000021b5670000002c71b10000002083e10000002adc240000001f5e470000002954f90000001e41e700000027dc3b0000001d30c80000002671730000001c28f40000002513970000001b2a2500000023c26b0000001a356e000000227d9000000019487f00000021447f0000001860cd0000002017910000001785d30000001ef4c300000016b2c00000001ddc5d00000015e5820000001cce500000001520090000001bc9e00000001462f50000001acef000000013ac6200000019dcf300000012fcc900000018f3c30000001253160000001812e200000011aed0000000173a30000000111153000000166951000000107836000000159fdd0000000fe57400000014ddd00000000f57b700000014229e0000000ecf56000000136e260000000e4bdb00000012c0340000000dcd3b00000012189c0000000d53070000001176d90000000cdcce00000010daca0000000c69680000001044930000000bfba20000000fb3c10000000b90160000000f27e40000000b2a480000000ea12c0000000ac8070000000e1f5a0000000a688f0000000da2560000000a0cd80000000d293a00000009b4560000000cb4b4000000095f3e0000000c4458000000090d350000000bd7e600000008be110000000b6f4d0000000871550000000b0a850000000827e90000000aa92e00000007e0870000000a4b72000000079b7f00000009f0f80000000759440000000999b30000000718ad00000009459200000006db2100000008f444000000069ef800000008a5fc0000000665c2000000085a57000000062e0800000008117300000005f87e00000007cb1a00000005c3dd00000007872b0000000592130000000745b30000000561ce0000000706620000000533aa00000006c9b10000000506fa000000068ec500000004dbb800000006561100000004b1f7000000061f450000000489c000000005ea7a00000004633a00000005b774000000043d6500000005864800000004196b0000000556c700000003f6ce0000000528e600000003d55500000004fc8700000003b51700000004d1ef0000000395e000000004a8a60000000377e00000000480d3000000035ade000000045a7c000000033e8d00000004356900000003239b0000000411950000000308a500000003eef300000002ef5500000003cd7d00000002d6f000000003ad4400000002bf38000000038e2900000002a884000000036ff800000002925b0000000352ea000000027d150000000336b60000000268b6000000031ba300000002550800000003019500000002422a00000002e825000000022fe500000002cff0000000021e5500000002b862000000020d4e00000002a17900000001fc9b000000028b6800000001ec6a00000002760500000001dcec00000002617d00000001cdee000000024db000000001bf4a000000023a7100000001b13e0000000227e200000001a3330000000216160000000195fb0000000204db00000001895100000001f3e8000000017d0300000001e39900000001715300000001d40900000001661300000001c4c8000000015af200000001b60f00000001505f00000001a7e2000000014622000000019a20000000013c53000000018cfb0000000132c90000000180340000000129830000000173da0000000120ac000000016839000000011815000000015cad000000010fc60000000151890000000108000000000146be000000010042000000013c5e00000000f88c00000001325a00000000f0e40000000128a900000000e997000000011f2500000000e2a700000001160100000000dbd4000000010d4d00000000d54b0000000104df00000000cf1600000000fc7100000000c91d00000000f44500000000c32a00000000ec4f00000000bd7e00000000e49900000000b7fd00000000dd2600000000b2b200000000d5f200000000ad9e00000000cf1500000000a87700000000c88f00000000a39b00000000c214000000009f1000000000bbe9000000009a9400000000b63900000000963000000000b0a40000000091ff00000000ab3b000000008dd200000000a5f90000000089e400000000a0f3000000008622000000009c3800000000828300000000978b000000007eb900000000930e000000007b27000000008eb5000000007795000000008a970000000074130000000086ac0000000070ac0000000082cf000000006d5d000000007ef7000000006a3f000000007b2f0000000067490000000077880000000064530000000073ed00000000616a000000007065000000005eb3000000006cfa000000005c0e0000000069c400000000599c0000000066b70000000057380000000063ab0000000054eb0000000060af000000005293000000005dee00000000505f000000005b41000000004e220000000058d6000000004c0e00000000566d000000004a0f00000000540700000000482d0000000051a400000000464e000000004f5b00000000448b000000004d2e0000000042e7000000004b0c00000000412c000000004912000000003f6600000000471e000000003dba000000004547000000003c2f000000004388000000003a8d0000000041cf00000000390c000000003ff80000000037a6000000003e4100000000365e000000003ca7000000003531000000003b010000000033fe0000000039720000000032b00000000037f400000000315a000000003697000000003034000000003564000000002f18000000003421000000002e2f0000000032d7000000002d43000000003176000000002c35000000003045000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify110 : check (it pt95 15) pt110 = true := by decide +kernel
theorem sound110 : Sound pt110 := transfer sound95 15 verify110

def pt125 : State := ⟨125, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x40c1210ad0002a31c7e8a0003e4a99d45000289d0938d0003bec1e2a5000271742afb00039a4c30d700025a0009bc0003773e19db0002435aaf3b0003558275b700022daa6cec000335100869000218c8d9ab000315da8c57000204b156040002f7d5517b0001f159431c0002daf4cf650001debc19c40002bf2e4eba0001ccc7469b0002a4768a420001bb5ecd0500028ac36af60001aaba523d0002720b0c4900019ac480f200025a43a71f00018b65bc9d00024364221b00017c9d147300022d63a39900016e5a677600021839a4cd000160a19a50000203ddf2eb0001537139730001f048ba1b000146c0a0510001dd72b38100013a88062f0001cb53e0fb00012ec4dd9f0001b9e5a0f500012372082c0001a9213d150001188dd52000019900c8d000010e12daea0001897cd02c000103fc670700017a8ff9f20000fa451f1800016c3c134d0000f0e14eae00015e6c1ca70000e7e1cac600015122a6830000df378af20001445a8d680000d6dfb40a0001380f05f70000ced9e66600012c3b12630000c721b17c000120da392b0000bfadb9c3000115e9597a0000b8862fd400010b61a0080000b1a0881c0001014072660000aafcf2920000f781ca4a0000a49bc12a0000ee21f02100009e785f6a0000e51d47260000988d14e20000dc705573000092ce3ac20000d417c58400008d554cf80000cc10615a00008810852d0000c4570a47000082fdf6510000bce8ca6800007e1c51b60000b5c2e763000079696bed0000aee25ce2000074e249840000a844a96800007087ae360000a1e73fbc00006c56673500009bc7af2e0000684c40a9000095e3d7ab00006465179900009038fbd7000060a8010000008ac52f5900005d0e7d1c000085865577000059950cbc0000807a6d790000563eb3f500007b9f903e00005307c6b9000076f3c87400004ff1053100007275608a00004cf61a9300006e228eaf00004a1952a2000069f9afd700004757e7ff000065f92fa7000044b0dcef0000621f85a200004223446000005e6da2e300003fad964400005add289800003d4f421a0000576f446a00003b08293a000054229fb6000038d683a9000050f5fa51000036b9b9e800004de81bb7000034b09e5c00004af7d997000032b6354500004824211f000030d401760000456bc17200002f041afb000042cdbf4400002d45725b0000404919e700002b94627000003ddcdadf000029f531a300003b88135c00002865865300003949f84b000026e59b54000037217d7000002574462b0000350dee040000241095bb0000330e7356000022ba25f400003122539300002170980100002f48ceb500002033050f00002d812e4900001f019cda00002bcac7ed00001ddb3b7c00002a24f3f800001cc022ab0000288f0d3400001baf622800002708806500001aa8738a00002590b4c2000019abb4d5000024271ad7000018b84e51000022cb5174000017ce20ac0000217c828e000016ec5cfb0000203a57ea00001612fa2800001f045d5a00001541d78000001dda10150000147731c700001cbb050c000013b45d9d00001ba6cfba000012f9d37300001a9d0609000012442da90000199dd1b500001197541c000018a7aec5000010f0ad8b000017bad49c0000105069e8000016d6f47f00000fb623a0000015fba1a900000f2180be00001528926c00000e925b470000145d776900000e08664d0000139a03d900000d83bf9b000012ddeda400000d041ccd00001228edcc00000c8925680000117abf0300000c125924000010d31f5300000ba05afd00001031ce5600000b32664e00000f96919000000ac8bb1a00000f012d0000000a62a5c900000e7167e900000a005d0800000de70bf8000009a1f95f00000d61e78200000946f12f00000ce1d168000008eef4f800000c667de70000089aae5100000befcda20000084990d200000b7d93c8000007fb624100000b0fa58e000007b033f900000aa5d90c00000767acd800000a40088b00000721e1a2000009de0e46000006dea4490000097fbdcc0000069d101000000924f8390000065ec0a1000008cd9b7600000622c1e50000087986ab000005e8ff4f0000082899e5000005b15f2c000007dab6b30000057bca0e0000078fea310000054816b700000747c1b4000005165ebb000007024e93000004e65f17000006bf759b000004b853fd0000067f1f160000048bf072000006413256000004613c4d00000605994300000437d950000005cc3aad0000041036e300000595026a000003e9f5a70000055fdc3c000003c535ad0000052cba14000003a1c376000004fb7c1c0000037fb4d2000004cc17280000035ed5370000049e77380000033f351a000004728c9600000320caca0000044848e3000003037b2d0000041f97a4000002e73b21000003f86c2f000002cbf793000003d2b7cd000002b1c417000003ae6c430000029826560000038b7bf00000027fdcd900000369da28000002687dc30000034979af00000251f84f0000032a4f280000023c45460000030c4e21000002274dcc000002ef6c46000002132ec4000002d39ed3000001ffa087000002b8da75000001ecf2890000029f1597000001dafb70000002864728000001c9ab230000026e7329000001b8fcb7000002577514000001a8e5250000024151f70000019965140000022c04e50000018a712b0000021780210000017c183e00000203bf070000016e41e9000001f0bb3800000160ee64000001de6bd600000154094c000001cccafe00000147a9d2000001bbd2090000013bbbc5000001ab7aa5000001303be20000019bbf16000001252c4c0000018c99100000011a83f30000017e03480000011021f30000016ff84a000001062f630000016272cb000000fca91e000001556e21000000f37de600000148e528000000eaa8bb0000013cd32d000000e22938000001313418000000d9efd900000126034e000000d20c1f0000011b3cc8000000ca70c100000110dc71000000c319a700000106de9b000000bc0954000000fd3f96000000b53707000000f3fbfd000000aea68f000000eb118c000000a854d4000000e27a1e000000a23dbe000000da34330000009c6030000000d2413000000096bbc4000000ca94e8000000914880000000c331230000008c0b03000000bc137600000086fead000000b53913000000821818000000ae9f980000007d677b000000a8447f00000078dfe2000000a225550000007486a40000009c405400000070468b0000009692b80000006c3e0b000000911aea000000685b670000008bd6b200000064963700000086c3fc00000060f6bf00000081e1070000005d7ba00000007d2c810000005a227c00000078a42500000056e56800000074464900000053c8c60000007011fe00000050c8900000006c05a30000004de515000000681ea20000004b1ae8000000645c55000000486c5f00000060bd3a00000045d3510000005d404200000043514500000059e47300000040ea5800000056a7a50000003e9a720000005389820000003c5a110000005088390000003a33450000004da394000000381e320000004adb62000000361df1000000482bfa0000003430470000004595550000003255530000004316ff0000003084f400000040b01b0000002ecb3b0000003e5f780000002d22050000003c249d0000002b88a500000039fec100000029fe0c00000037ed07000000287feb00000035ee6f00000027107d00000034025500000025af2100000032289500000024555200000030600a000000230d2a0000002ea79b00000021d0670000002cff88000000209d570000002b66a40000001f77dd00000029dd250000001e5d0100000028612c0000001d4b6100000026f3730000001c44910000002592b80000001b464c000000243eda0000001a51f800000022f7910000001965d900000021bbcf00000018818b000000208b8900000017a61a0000001f664300000016d1be0000001e4b990000001602020000001d3bcb000000153dbc0000001c35250000001480e60000001b37b800000013c9000000001a43bb0000001317f9000000195857000000126e3b00000018757200000011ca74000000179a9f000000112cd500000016c7b200000010947e00000015fc4900000010010300000015383e0000000f73b8000000147b340000000eea5300000013c4ca0000000e66c00000001315170000000de776000000126b7e0000000d6cfb00000011c80e0000000cf6b4000000112a6d0000000c84eb0000001092910000000c17130000000fffee0000000bacd70000000f72650000000b45310000000eea2b0000000ae2620000000e66d00000000a819e0000000de7df0000000a25e50000000d6d9600000009cd850000000cf7ae0000000977980000000c862e0000000925230000000c183700000008d5680000000bae490000000888c00000000b4838000000083ed60000000ae59c00000007f7ae0000000a868400000007b2890000000a2acb00000007704800000009d247000000072fba000000097cf100000006f164000000092a9400000006b58900000008db12000000067b32000000088e800000000643ae00000008444f000000060d5e00000007fcfb00000005d97c00000007b80b00000005a7150000000775800000000576d300000007354e00000005473b00000006f757000000051a2b00000006bb8d00000004ee9d0000000681a800000004c507000000064a53000000049cb400000006147e0000000475a900000005e08600000004500a00000005ae6c000000042bcc000000057e5800000004090d000000054f8c00000003e6d000000005226a00000003c64800000004f6f400000003a6f100000004cd090000000388a000000004a452000000036b5e000000047d25000000034eef0000000457560000000333b20000000432ce000000031969000000040f9100000002ffb700000003ed7700000002e71500000003cc8400000002ceba00000003acc000000002b7c9000000038df900000002a179000000037044000000028bd90000000353970000000277480000000337aa000000026344000000031cfe000000025018000000030312000000023da900000002e9fe000000022be400000002d221000000021ad800000002bab4000000020a3500000002a41000000001fa00000000028e3500000001ea4a00000002790e00000001db000000000264af00000001cc3500000002510200000001bdd4000000023df000000001aff1000000022b8a00000001a2810000000219dd0000000195ae0000000208b10000000188e200000001f7f7000000017cc400000001e7d100000001715700000001d82c00000001664400000001c8ff000000015b9a00000001ba6600000001512000000001ac340000000146e9000000019e84000000013d590000000191660000000133f2000000018490000000012ae4000000017849000000012259000000016ca20000000119f20000000161370000000111b9000000015635000000010a08000000014b540000000102670000000140f900000000faf90000000136e900000000f395000000012d2000000000ec5a0000000123c300000000e537000000011ab100000000de6b0000000111c000000000d7f100000001094100000000d1b40000000100ff00000000cbc700000000f8db00000000c60800000000f0d200000000c05700000000e8fd00000000bacb00000000e15200000000b5b100000000da1100000000b09c00000000d30a00000000ab9700000000cc6200000000a6b900000000c60700000000a1fd00000000bfd2000000009d9f00000000b9ce00000000995400000000b44000000000952000000000aef200000000911d00000000a998000000008d2c00000000a481000000008939000000009fc5000000008598000000009b210000000081f90000000096a2000000007e70000000009260000000007add000000008e29000000007772000000008a1100000000740000000000863e00000000709a00000000827f000000006d68000000007eba000000006a48000000007b1900000000675500000000777a0000000064790000000073f4000000006198000000007075000000005ee6000000006d24000000005c4d0000000069eb0000000059d70000000066de0000000057880000000063ed00000000553a0000000060f70000000052ff000000005e350000000050c9000000005b92000000004eb700000000591a000000004c9a0000000056ca000000004ab00000000054730000000048e3000000005226000000004710000000004fea000000004553000000004dc20000000043c0000000004bb40000000042330000000049d10000000040780000000047e6000000003eca000000004616000000003d3d000000004460000000003bbf0000000042d4000000003a3200000000411b0000000038be000000003f4d00000000376f000000003db9000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify125 : check (it pt110 15) pt125 = true := by decide +kernel
theorem sound125 : Sound pt125 := transfer sound110 15 verify125

def pt140 : State := ⟨140, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x3a9bbcac600025fb3fb07000386149d8c000248f1e809000363c9618200023306c8c4000342cccffa00021decf6ae000323157afd0002098cdf700003049040a00001f60939c40002e734c7e70001e33f74150002caf7f88a0001d12b3caf0002afce5a030001bfc38bed000295ad7de80001af03c7da00027c8bb44300019edb41330002645ecc4c00018f313ff400024d1da5ec000180371801000236bf4fa2000171da826f0002213af21c00016405c5e900020c8852e1000156b7c75c0001f89f7118000149e28fcf0001e578971100013d893a280001d30c5b08000131aa9d080001c153a8450001263f0fab0001b047ead200011b3f35cb00019fe1e81e000110a93da40001901ba0bf00010678168c000180ef032d0000fcaa94b100017256b3ea0000f33bba520001644bf50f0000ea2736b3000156c9f0830000e16883d8000149d248f10000d8f4b40300013d51fdb20000d0db3b1b0001314b62090000c90e8db4000125b9d02c0000c18bd9fb00011a98f1d60000ba53215900010fe443860000b3600f9600010597b9660000acaa8ad60000fbb07f2e0000a639ca3c0000f228680c0000a0042a750000e8fd19f500009a0a22dd0000e02af05f0000944ba3720000d7ae8f1c00008ec4f7210000cf84b17700008970b19d0000c7aa327b0000844457020000c01c0e5800007f570ccd0000b8d75d1600007a9881ce0000b1d94c850000760757150000ab1f2ec8000071a2221f0000a4a68c7600006d66fedf00009e6caaac000069534a620000986f4537000065678e3c000092ac0d27000061a11d7200008d20cd9200005dfdca2a000087cb9a1f00005a7a0aa8000082a9f86b0000571c1d3700007dba2acd000053de29a6000078fa48c1000050bd29c00000746881e700004dbba204000070031db800004ad681af00006bc856bc0000480e432c000067b6a0db0000455f1d74000063cc5e00000042cb212700006008132c0000404fb47700005c68528000003dec1758000058ebb8c800003b9f51b50000559320df00003968249300005258c5f600003745fd4100004f3db9a600003538b07a00004c40c5b10000333ebc8800004960c89100003157898d0000469ca74400002f821e31000043f3540800002db9d6cf00004163d5fe00002c0771ce00003eed193900002a65783e00003c8e3a9e000028d309cc00003a4651c50000274cddb1000038147fd3000025d6bd17000035f7ec690000246ea0e2000033efe00a00002314a873000031fb67cf000021c7dc8600003019e03a000020874f2200002e4a86e300001f52bad700002c8cb3ab00001e29bb3e00002adfb8e000001d0b809a00002942f12f00001bf84316000027b5c29f00001aeee728000026379550000019efc199000024c7d3ca000018f9e17700002365f8da0000180ce5e5000022117a24000017290fd5000020c9d5e20000164dabb500001f8eb4210000157a967e00001e5f5303000014af0f7100001d3b6469000013eb1c7a00001c227f620000132e91cc00001b142d8100001277e63e00001a100da2000011c83c2100001915bd8d0000112013b700001824dd730000107c48f20000173d92f500000fe074d40000165e7eac00000f4a2ff700001587d31200000eb9af09000014b948b300000e2e9657000013f27d5c00000da88c19000013332e0a00000d2778610000127b131d00000cab0c5c000011c9e70f00000c336cb40000111f66b300000bc04dd80000107b51f800000b51692700000fdd6a0100000ae63f8b00000f45730d00000a7f70f600000eb332eb00000a1c3f5700000e26749a000009bcefbb00000d9f01ac00000960d66400000d1ca706000009082ee500000c9f3331000008b3068100000c26797200000860e74a00000bb2546f00000811861000000b427f9a000007c57e7600000ad6de7f0000077c515e00000a6f489700000735c89700000a0b970c000006f1f266000009aba3f0000006b082640000094f4d190000067189a9000008f6703800000634dc32000008a0e537000005f9ae400000084e8ff6000005c17130000007ff51960000058b4cf7000007b30c95000005572b4500000769a3dc00000524f9e400000722fc00000004f49dd2000006df20a3000004c5f63a0000069daa1e0000049914b20000065ea7f80000046dc168000006220196000004442eb5000005e7a1810000041c1e17000005af7169000003f590a0000005795d48000003d035a3000005454e82000003ac6e3d00000513327b00000389e754000004e2f6ef00000368b9da000004b48f2700000348bbbe00000487de3800000329fc930000045cda2f0000030c50da0000043370b8000002efc2bb0000040b93c1000002d44cbe000003e53630000002b9d520000003c0455a000002a053930000039cb61600000287b4d00000037a7ab1000002700c2a0000035986ad00000258e93d00000339cd6900000242fb330000031b43700000022ddf20000002fddce30000021987c0000002e18f4600000205ed89000002c64f85000001f2fc50000002ac143d000001e0cf3d00000292d3b0000001cf23590000027a837d000001be43cb000002631b10000001ae072d0000024c92280000019e620a00000236ec560000018f4e870000022208bc00000180c4420000020deba500000172c211000001fa90e2000001653f9c000001e7ebca00000158483c000001d5f8490000014bc71f000001c4b07b0000013fbbf7000001b40c6a00000134138f000001a406a400000128e41a0000019499320000011e19ff00000185be7400000113b4050000017770ff00000109b34e00000169ab4c0000010010e10000015c6887000000f6ade00000014fa3d0000000edafc2000001435838000000e5130400000137818a000000dcc7fb0000012c1b30000000d4cabf0000012120ce000000cd1a4b000001168eb1000000c5aa080000010c60a8000000be871c000001029344000000b7a583000000f9228d000000b100f0000000f00b48000000aa9ca2000000e74a2a000000a47074000000dedc040000009e7f9a000000d6bec600000098c7e1000000ceed1600000093452a000000c7655b0000008df60b000000c028fa00000088d9f3000000b92cbd00000083eac4000000b272610000007f2c98000000abf7bb0000007a9b0b000000a5ba2d000000762bcc0000009fb7b500000071ed6300000099edd60000006dd3b0000000945a7b00000069e4410000008efbd5000000660b1000000089cf9700000062640300000084d4290000005edee70000008007a20000005b74c50000007b6819000000582c3500000076f3ee0000005504da00000072a9f400000051fc7d0000006e88460000004f0d560000006a8cf70000004c3b7600000066b7ad00000049834b00000063069f00000046e4ec0000005f7798000000445d520000005c09c100000041ef0700000058bbf40000003f93c7000000558d550000003d4d72000000527cdd0000003b200c0000004f888b0000003907440000004cb01800000036fc7800000049f1eb0000003508a2000000474ddb0000003324ae00000044c3990000003153f3000000424ffa0000002f94260000003ff2da0000002de5730000003dabd90000002c40350000003b7a190000002aaf4a000000395cc1000000292d6e00000037534800000027ba32000000355cc900000026541f00000033789a00000024f92900000031a5eb00000023aba60000002fe40e000000226b100000002e32de0000002131290000002c91620000002007320000002afe850000001ee77e000000297a8b0000001dd08400000028047b0000001cc5f5000000269c5f0000001bc5160000002540870000001acca700000023f1c500000019ddf000000022aeba00000018f6ec0000002177810000001818c5000000204bb900000017421c0000001f2a710000001672630000001e139f00000015aad00000001d06d500000014e9c10000001c03b4000000142cdf0000001b0a8b000000137a500000001a199900000012ce7900000019312200000012270400000018514e0000001185d000000017794c00000010eb3e00000016a90400000010561b00000015e0220000000fc68b000000151e6a0000000f3b9200000014639a0000000eb54b00000013af720000000e34cb0000001301c70000000db7af000000125a1d0000000d3fa700000011b8a40000000ccb9d000000111ca70000000c5bd80000001086520000000befe50000000ff5540000000b881a0000000f699a0000000b23fc0000000ee29d0000000ac3050000000e60500000000a645e0000000de2d50000000a0a070000000d69d600000009b19c0000000cf4ed000000095de30000000c8430000000090d480000000c179200000008bebc0000000baed80000000873570000000b496a000000082a750000000ae7b600000007e4740000000a898c00000007a0d70000000a2e84000000075f8e00000009d6b200000007202500000009820300000006e37900000009303000000006a83c00000008e14f000000066f1c000000089534000000063866000000084b9c0000000602e40000000804cd00000005cfb000000007c03b000000059df6000000077e18000000056e8d000000073e4200000005402e0000000700b00000000513cf00000006c53500000004e86a000000068bb600000004bf3000000006545b000000049748000000061ec000000004712400000005eb43000000044c4c00000005b940000000042893000000058948000000040626000000055ab100000003e4e3000000052dd800000003c4df00000005026c00000003a58200000004d89e00000003879e00000004b027000000036ab6000000048901000000034eb200000004631f0000000333bc000000043ec900000003199a000000041b6900000003008800000003f95800000002e82700000003d86f00000002d09000000003b8b800000002ba030000000399fa00000002a34e000000037c41000000028e0e000000035f7b0000000279a100000003439d0000000265c60000000328d00000000252e4000000030ed900000002409400000002f5be000000022f0900000002dd91000000021e2700000002c644000000020da500000002afb500000001fdc300000002998100000001ee2e00000002844d00000001df1f000000026fe100000001d07f000000025c0c00000001c2290000000248ef00000001b44e00000002366100000001a6d30000000224880000000199f000000002134e000000018d7400000002029f0000000181aa00000001f2410000000175d900000001e26e000000016ad300000001d34800000001603e00000001c45e0000000155d900000001b616000000014bd200000001a83d00000001422f000000019adc0000000138bb000000018df6000000012fc300000001818e000000012724000000017579000000011efd000000016a250000000116ed000000015f12000000010f1900000001541a00000001078c000000014994000000010031000000013f5700000000f8d300000001358500000000f1b2000000012be500000000eab20000000122b200000000e3dc0000000119c900000000dd2200000001111b00000000d6aa00000001089700000000d0be00000001006200000000cae500000000f85300000000c55000000000f07900000000bfca00000000e8a700000000ba7500000000e10900000000b56300000000d9c300000000b09000000000d2c000000000aba900000000cc2b00000000a6c800000000c5e200000000a23a00000000bfc9000000009deb00000000b9f80000000099b800000000b4790000000095ae00000000af300000000091da00000000aa04000000008e0400000000a4e8000000008a3c00000000a03d00000000867f000000009bca0000000082f6000000009752000000007f6a000000009342000000007c02000000008f36000000007881000000008b3500000000751e00000000874c0000000071b8000000008395000000006e69000000007ff0000000006b4c000000007c4a0000000068450000000078ba0000000065680000000075260000000062a80000000071ac000000005fec000000006e45000000005d59000000006b0a000000005ae60000000067ee00000000589c0000000064f500000000566700000000621c000000005428000000005f58000000005209000000005cb0000000004ff7000000005a3f000000004e030000000057e8000000004c040000000055ad000000004a550000000053650000000048950000000051390000000046d9000000004f2400000000452f000000004d1b0000000043b6000000004b2c00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify140 : check (it pt125 15) pt140 = true := by decide +kernel
theorem sound140 : Sound pt140 := transfer sound125 15 verify140

def pt155 : State := ⟨155, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x35aef450c000229a3ab1700033a4a4f63000214ea533800031ae3d3a9000200f4d0120002fcafac5a0001edbdd1a50002dfa539370001db2fdda20002c3b2f6ab0001c96a978f0002a8d1425f0001b84eab7400028ef5f4ad0001a7d7d982000276168e38000197fe14f700025e2983ad000188bd2c3c00024725f79800017a05efc200023102967f00016bc1d91800021bb706e500015e1dde430002073b18fb00015109785a0001f386b5ad000144707dbd0001e0925563000138524d640001ce56a48c00012ca1f37c0001bccc951e000121627f780001abed5e4500011692c88000019bb284bc00010c2beea700018c1603c80001022706f900017d113d0d0000f88285f800016e9eb3b90000ef39cf13000160b8d9ef0000e64bd2ad0001535ac8270000ddb404d40001467e53080000d56e78c300013a1f0cdd0000cd770f9700012e3e763d0000c5c3d56a000122cb284c0000be62f58a000117c744b30000b747d9e500010d2e8af30000b0702cf3000102fd02b10000a9dbccf00000f92e8a180000a386ece10000efbf6d2000009d6a18680000e6ad152f0000978be3e60000ddf1da84000091e387730000d58b968900008c7181190000cd76f32f0000873593960000c5b0dd3c0000822c9cab0000be3656bd00007d517c8d0000b7047e940000789ab47d0000b018925d0000741d5fac0000a96fe8f000006fca9eea0000a307ed0300006ba1309a00009cde2afc0000679fbfcb000096f060d2000063c4acaa0000913c0e820000600d832a00008bbf213800005c7ac0cd000086777b9600005909f6400000816318e2000055b9275900007c803617000052851c64000077cc8e4f00004f7386d20000734689c800004c7f126600006eec691f000049a4fc9800006abc8326000046e7929b000066b544770000444407d4000062d50e12000041bacda200005f1a754b00003f48782f00005b83fee000003ceed179000058104fee00003aab947c000054be194b0000387e02250000518c15cb00003665476d00004e7b0df0000034603a5200004b85b8e40000326e5656000048ad11790000308f734c000045effb6800002ec230f50000434d6dc100002d060365000040c4651900002b5a070300003e53eaad000029ba010600003bfb1ab30000282dec03000039b8f869000026b0cc160000378cb3e200002541d501000035757823000023de08b000003372794300002288d69e00003182f13000002140706b00002fa637a800002004e8ec00002ddb6e6800001ed56b0c00002c21ff6300001db10c0900002a7938ca00001c979f36000028e0809900001b88b8310000275737bb00001a83a95f000025dcc6dc0000198897b600002470a0ea000018969099000023123ac6000017add16c000021c10b7d000016cd8cbf0000207c9917000015f55c5700001f4464d500001525871800001e17f7c00000145d61f800001cf701710000139cd45a00001be0d02c000012e32a6100001ad51c45000012306949000019d385c2000011846895000018dba022000010ddbe17000017ed12460000103d7c1000001707826300000fa40c830000162a988600000f0e9c3000001556777300000e80698a00001489dd0000000df74d32000013c4f7a000000d736d020000130785c800000cf47ca2000012512d9700000c7a268a000011a1b19300000c0459f9000010f8d05e00000b92cc2e0000105649f000000b259e9500000fb9e11700000abc8c5400000f235add00000a57534600000e927dcc000009f583ea00000e07131e00000997a9ef00000d80e56c0000093d1f8300000cffc45e000008e61cc900000c837ddd000008920a7400000c0be32700000841191500000b98c6eb000007f3580400000b2a0042000007a862cd00000abf6cef0000075fea4100000a58cded0000071a8289000009f60949000006d7b27200000996f9c6000006974d3f0000093b7bd8000006595dbc000008e36cb70000061d9d800000088ead0f000005e41c610000083d1d78000005acb195000007ee994b00000576a70e000007a30692000005434ab80000075a496200000511da9e000007144659000004e23e5e000006d0e2fe000004b4674b00000690060a000004883b6e00000651ba2c0000045d9c2000000615a05c000004349de7000005dbc6fb0000040d0a8a000005a41744000003e7125e0000056e7dd7000003c27a9c0000053ae6160000039f431e000005093da80000037d2525000004d96faa0000035c75cf000004ab6b2b0000033ceb3c0000047f1f720000031e9d430000045480c20000030162d50000042b749c000002e54ced00000403f1e5000002ca3086000003dde7ef000002b01a04000003b9499200000297036e000003960af20000027ed3d5000003741af4000002678640000003536f6b0000025105e800000333fbaa0000023b667c00000315b43c000002264288000002f88d96000002123589000002dc7d77000001feea11000002c17889000001ec5134000002a7759b000001da65860000028e6a2a000001c91550000002764ded000001b876d90000025f17c0000001a84e5a00000248be2600000198e0a00000023339540000018a07420000021e81cf0000017bb8e20000020a9aa20000016defdb000001f765cb00000160a371000001e4e73c00000153d4e4000001d31b0f0000014779b4000001c1f5a40000013b9d58000001b17364000001302ddf000001a18eae0000012528f20000019240300000011a7df800000183833500000110424c00000175520e0000010662d400000167a7a4000000fcdf2d0000015a7f06000000f3b9170000014dd308000000eae86f000001419f67000000e250f200000135df7d000000da163c0000012a8ed1000000d233f90000011fa97d000000ca9c8e000001152b7b000000c34d380000010b107e000000bc434c00000101556b000000b573b2000000f7f639000000aeeac3000000eeefe3000000a89dd8000000e63eb2000000a2881a000000dddf990000009cae4f000000d5cfbb00000097074e000000ce0c32000000919667000000c692ea0000008c59b1000000bf5f30000000874d74000000b86f5d000000827075000000b1c4cb0000007dc261000000ab553d000000793dbf000000a5223500000074e5e40000009f29b700000070b68200000099696a0000006ca70f00000093df8400000068c4020000008e897e0000006502070000008965b800000061669a00000084725c0000005ddfdb0000007fad360000005a86960000007b1507000000574c7300000076a7f4000000542b0c0000007264600000005128b70000006e48820000004e44700000006a539c0000004b7c430000006683b500000048cb7700000062d71d00000046355a0000005f4d8400000043b6a30000005be548000000414fb4000000589c420000003efd510000005571ef0000003cc24f0000005264f80000003a98e70000004f74ba0000003882770000004ca0480000003682a100000049e5a700000034957d0000004744c700000032b58f00000044bc1c00000030eac0000000424b750000002f2e930000003ff2890000002d840e0000003dae880000002be8dd0000003b7f2f0000002a5d6000000039644400000028dac2000000375ce8000000276ac200000035685500000026084100000033861300000024b33900000031b54e000000236a7d0000002ff55b000000222c2d0000002e459900000020f9ce0000002ca5480000001fd3020000002b145e0000001eb2600000002991e30000001da07c000000281cec0000001c981800000026b5a00000001b97de000000255b2c0000001aa2d0000000240d8b00000019b6b900000022cb4f00000018d24800000021951b00000017f69c0000002069a90000001721fc0000001f492f0000001655890000001e333600000015900a0000001d26dc00000014d0e90000001c243a0000001419670000001b2ad500000013679f0000001a3a5600000012b9b200000019531000000012153900000018736d0000001176ea000000179b8b00000010dc9100000016cbad0000001047f50000001603050000000fb95f0000001541750000000f2fdd0000001486c20000000eab9000000013d2a40000000e2bd20000001324f30000000daff8000000127d660000000d395100000011dbdf0000000cc5c1000000113fe40000000c56eb00000010a9930000000bebbc00000010185e0000000b84ca0000000f8c6f0000000b21340000000f05670000000ac1320000000e83310000000a64a20000000e05630000000a0b070000000d8bf500000009b36d0000000d1701000000095fff0000000ca626000000090e740000000c392200000008c0fe0000000bcfe50000000876720000000b6a7e000000082dba0000000b08d200000007e8130000000aaa1600000007a49d0000000a4ed40000000763a000000009f6dc0000000724e500000009a1d000000006e869000000094fb100000006ad8400000009008500000006753700000008b3f1000000063e6f000000086a2d0000000609700000000822e500000005d66800000007de0a00000005a4c4000000079ba700000005756c000000075b6800000005472c000000071d7a000000051b0b00000006e1ae00000004f03d00000006a7dc00000004c742000000067008000000049ee8000000063a440000000478a600000006063d0000000453d000000005d3b500000004309500000005a38f000000040e6b0000000574ba00000003ed3700000005475e00000003cd12000000051b8400000003ae4700000004f18200000003908c00000004c8b800000003734700000004a13500000003574d000000047b03000000033c5500000004564700000003225600000004328f00000003093800000004103400000002f0b100000003eed000000002d95000000003cea700000002c2b400000003afa600000002aca50000000391a800000002977100000003749d000000028239000000035868000000026e9e000000033d1e000000025bab0000000322e100000002493200000003098e0000000237bb00000002f0dc0000000226c800000002d93d00000002166700000002c26000000002067900000002ac1300000001f6d800000002967800000001e7cb00000002816300000001d93b000000026d7500000001caf3000000025a0700000001bd1800000002472000000001af740000000234f200000001a26a00000002236f0000000195c90000000212770000000189b10000000201f2000000017e1300000001f1df00000001731600000001e24100000001682c00000001d335000000015dca00000001c4980000000153b700000001b6630000000149e400000001a8ae000000014091000000019b7d00000001378f000000018eba000000012e9000000001826300000001264b00000001769a000000011e51000000016b4100000001168700000001605f000000010efd0000000155a00000000107a6000000014b0500000001006c00000001410600000000f94600000001373a00000000f219000000012dac00000000eb4900000001246e00000000e49f000000011ba200000000ddfc0000000112fa00000000d76d000000010aa100000000d17f00000001025f00000000cbd700000000fa5100000000c63b00000000f27300000000c0d700000000eab900000000bba700000000e30300000000b6ca00000000db8f00000000b1fa00000000d46c00000000ad5600000000cdc600000000a88200000000c77300000000a3e200000000c162000000009fb900000000bba6000000009b8700000000b65600000000976300000000b11c00000000939300000000abfc000000008fdd00000000a6f8000000008c2400000000a226000000008871000000009dc60000000084bd000000009968000000008152000000009528000000007dd7000000009135000000007a7c000000008d5100000000770a00000000895d0000000073b600000000858a00000000705f0000000081ef000000006d24000000007e56000000006a20000000007ac40000000067370000000077430000000064720000000073be0000000061b8000000007053000000005f38000000006d02000000005cb90000000069de000000005a7b0000000066e000000000584a0000000064050000000056250000000061390000000053f1000000005ea40000000051e5000000005c1a000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify155 : check (it pt140 15) pt155 = true := by decide +kernel
theorem sound155 : Sound pt155 := transfer sound140 15 verify155

def pt170 : State := ⟨170, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x31a99aa300001fd6fbd7c0002fc69855e0001ea60467a0002df5fcd4b0001d804d90f0002c37147520001c65869fc0002a895fbb80001b547b17c00028ebdb9410001a4ef593c000275e171d800019532b3de00025df7c34b0001860ddbec000246f6f9700001777969ec000230d6426600016971856300021b8d6bf000015be833b400020713d7a100014ec8bca00001f361cda10001423c82250001e06fbca90001363450b20001ce362a8700012a9d9ad00001bcae212500011f77cf380001abd0daf3000114b7029500019b97d29f00010a5e07b300018bfcc2900001006bccac00017cf9ad3f0000f6d9ff5000016e8902200000eda24371000160a4a3290000e4c32e82000153477d870000dc3883040001466c6f0d0000d40148bf00013a0eeef80000cc19517600012e2949320000c47d0030000122b765990000bd288a88000117baa91c0000b612c65b00010d22fb510000af48c120000102f255810000a8bee6e70000f924c9b80000a273117b0000efb6ac3700009c6521b10000e6a42aec0000969199ed0000dde9d968000090f18f9d0000d585532700008b8b3fc10000cd715d680000865657450000c5abfb220000815388270000be3216bd00007c825f320000b700d83d000077e033750000b0157bab0000736815e40000a96d575000006f117d6a0000a305de0500006aefb3e600009cdc9a5c000066f508fa000096ef28a7000063206c7c0000913b44e800005f7098be00008bbed89e00005be40fb40000867793d1000058788fd5000081638bd80000552e8f0f00007c80cc1200005203d04e000077cd76ac00004ef67c8000007347eab200004c039e7600006eee0efd00004930764b00006abe6a71000046781bb3000066b75f7f000043d80327000062d764e5000041524bea00005f1d05b500003ee4631100005b86c21300003c8eaa05000058134abb00003a4e11f9000054c140ae0000382421b20000518f632c0000360ed9d200004e7c7c0a0000340d82a100004b875ed00000321f5b22000048b0c51c000030434f7d000045f3cb1200002e78e39c0000435158fe00002cbff20d000040c8681a00002b1736fe00003e58034e0000297e327a00003bff3ada000027f40d82000039bd2a8b00002674ed9f00003790ff8b00002508283700003579d04e000023a927a600003376dc760000225730aa000031875f020000210f801600002faa9b4d00001fd53f7b00002ddfda1600001ea6c56e00002c267fc300001d8423fc00002a7dbea800001c6c9785000028e50c3700001b5f42e10000275bc3da00001a5c05a9000025e1571200001962795d0000247532dc00001871feaf00002316cb1e0000178ab60e000021c59d70000016abbfa90000208128ee000015d551f900001f48ef0e00001506b75800001e1c7ede0000143f8d4a00001cfb63200000138015a900001be52dd3000012c7b2a900001ad99469000012164c9e000019d7f29e0000116b3ddb000018e00615000010c687e3000017f175f5000010280ba80000170bdde000000f8e78bf0000162eeb6b00000efacc090000155a4b9e00000e6d67650000148dad2800000de3afa0000013c9303c00000d60a09a0000130baa7d00000ce244db00001255474a00000c68b7a1000011a5c9d800000bf3b938000010fcdf1d00000b82f8230000105a4e1e00000b16648100000fbdda5300000aadba0b00000f27488400000a49158800000e96602b000009e83a5000000e0aea8e0000098aea7a00000d84b29f00000930c03500000d0385c8000008da39bc00000c87327100000886c0d400000c0f8bf200000836887000000b9c63eb000007e9051500000b2d8f2b0000079e68b200000ac2e3be00000756b88c00000a5c3bb2000007119c6a000009f97755000006cecb4f0000099a5c470000068ecdd80000093ed28f0000065131cd000008e6b7cd00000615d03800000891eaec000005dcb216000008404bc9000005a595eb000007f1bd91000005708eb9000007a6231a0000053d72a80000075d5a770000050b9cdf000007174bd5000004dc3f50000006d3dd0f000004aea55b00000692f4f200000482ba73000006547ada00000458707b0000061857790000042fb171000005de94c5000004086076000005a6daac000003e2914e0000057136a5000003be108a0000053d938a0000039b09990000050bdf4100000379498c000004dc06cf00000358cc44000004adf93b0000033952c500000481a3210000031b2d8900000456f4c4000002fe13a90000042ddeb0000002e21e10000004065616000002c7268b000003e0425d000002ad3d27000003bb9b360000029438d300000398511f0000027c25a10000037657d400000264ffb500000355a4870000024ead1b00000336272e000002392b2000000317d68a000002246654000002faa6c5000002107104000002de8d3c000001fcebea000002c37f7c000001ea69a6000002a973c0000001d89a0b000002905f9f000001c76ee5000002783ab2000001b6e29500000260fb37000001a6e56c0000024a995a000001978d4c000002350cca00000188a0ef000002204cae0000017a61140000020c51ed0000016caafd000001f915680000015f754e000001e69a2800000152ba0b000001d4c42b00000146720f000001c397460000013a9dd2000001b30fc20000012f33f2000001a322d3000001243e4e00000193cd2500000119acdd0000018509990000010f7de100000176d15a00000105a30d000001692003000000fc2ead0000015bf06a000000f30f990000014f3dce000000ea4521000001430399000000e1d0d9000001373ce6000000d9aaf90000012be5f2000000d1b99200000120fa3a000000ca1e1f0000011675ce000000c2d4db0000010c54e7000000bbd09a0000010293e8000000b50e15000000f92ec8000000ae8b85000000f022a1000000a83f10000000e76baf000000a2341b000000df074c0000009c60e2000000d6f1df00000096c0bf000000cf28a7000000915721000000c7a8fe0000008c1c62000000c070330000008713aa000000b97c46000000823b9f000000b2c8fd0000007d90c5000000ac54a9000000791146000000a620a800000074bd39000000a0236c000000708f530000009a5e580000006c8b4200000094cfc200000068ac5e0000008f753700000064ea550000008a4d2f00000061514f00000085554d0000005dd6ec000000808c140000005a7ff50000007befd0000000573bf2000000777e7500000054224a0000007336ed0000005125a00000006f17530000004e3fbd0000006b1e5e0000004b765d000000674a3800000048c885000000639a5c0000004634f9000000600ccd00000043b6d30000005ca01f00000041512a0000005953f40000003f013e0000005626c00000003cc7620000005316930000003aa0970000005022f3000000388f870000004d4a99000000368e780000004a8cfe000000349ea200000047e92300000032c3f7000000455d6300000030fae400000042e98d0000002f3e05000000408c370000002d94db0000003e45310000002bf8d60000003c14550000002a6d7d00000039f6da00000028f07c00000037eca70000002781bc00000035f56e000000261af300000034106500000024c59a000000323cd0000000237cbb000000307a420000002240be0000002ec7ff000000210fc30000002d255a0000001fe8490000002b91ea0000001ecbfa0000002a0cb90000001dba580000002895dc0000001cae49000000272c760000001bb02b00000025cfa00000001abae1000000247f8a00000019cd2d000000233b6100000018e998000000220324000000180e1500000020d58e0000001739da0000001fb325000000166daa0000001e9ac800000015a7f60000001d8c9400000014ea090000001c882e00000014328b0000001b8cc80000001380ef0000001a9a5900000012d65a00000019b09e0000001230e200000018cf22000000118f0b00000017f64e00000010f5fe00000017248c00000010628e000000165a0b0000000fd2b60000001596fc0000000f486b00000014daab0000000ec3d30000001424f90000000e44140000001375ad0000000dc8ed00000012cc890000000d51c70000001229610000000cde35000000118bf50000000c6f9900000010f42c0000000c03e100000010618e0000000b9cb80000000fd4380000000b38ea0000000f4b9d0000000ad8b80000000ec7fd0000000a7bb60000000e48fa0000000a220a0000000dce6400000009cbb20000000d57f200000009781f0000000ce59c00000009267d0000000c777200000008d8900000000c0d29000000088c4f0000000ba65f0000000843f30000000b433f00000007fe740000000ae39800000007ba800000000a878400000007793a0000000a2e210000000739f400000009d81100000006fd150000000984f600000006c2500000000934b70000000689a000000008e7110000000652aa000000089c62000000061df70000000853f000000005ea4d000000080e2d00000005b88700000007cad30000000589020000000789a5000000055a7b000000074ada000000052def000000070e140000000502ab00000006d38200000004d974000000069aad00000004b167000000066405000000048b0b000000062f3f00000004655e00000005fc160000000441b600000005caa8000000041f0b000000059b0a00000003fe17000000056d5600000003de0c00000005409900000003bee100000005158d00000003a0c700000004ec280000000383c000000004c4300000000367b7000000049d3f000000034c1400000004779b0000000331d400000004537400000003187000000004306d00000002ffe5000000040e5300000002e82800000003ed8d00000002d13900000003cdc300000002bb3900000003af2500000002a5c30000000391900000000290da0000000374e8000000027cf8000000035906000000026935000000033e150000000256b800000003241c000000024515000000030b0b0000000233c500000002f2ba00000002237200000002db5800000002135700000002c4b00000000203b700000002ae9800000001f47400000002991000000001e59e00000002845c00000001d76b00000002704e00000001c963000000025d1d00000001bbac000000024a8000000001ae5500000002385400000001a18000000002270100000001952d0000000216240000000189320000000205b8000000017dd100000001f5aa0000000172f000000001e6300000000168a200000001d736000000015e2800000001c88200000001543200000001ba6d000000014ab100000001aca7000000014170000000019f860000000138a20000000192d90000000130040000000186880000000127a2000000017aa0000000011fe8000000016f7400000001183c00000001646b0000000110c70000000159cd0000000109a8000000014f4700000001028a00000001450c00000000fb74000000013b8000000000f4690000000131ea00000000ed870000000128b300000000e6f3000000011fb400000000e07300000001172000000000da02000000010ea000000000d3e200000001066200000000ce3e00000000fe3700000000c8c800000000f65500000000c35600000000ee8600000000be2c00000000e6db00000000b94900000000df3700000000b49e00000000d7e900000000afeb00000000d11000000000ab4900000000caa800000000a69c00000000c48c00000000a22c00000000bead000000009e3600000000b948000000009a1000000000b42b00000000961900000000af0f00000000926700000000a9ef000000008ecf00000000a51a000000008b2500000000a09d000000008790000000009c4f0000000083e40000000097f800000000808f0000000093ed000000007d3200000000901e0000000079dd000000008c5200000000767400000000887800000000732f0000000084a9000000006fe700000000812c000000006cc9000000007dad0000000069d2000000007a1f0000000067000000000076ad00000000644e00000000733700000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify170 : check (it pt155 15) pt170 = true := by decide +kernel
theorem sound170 : Sound pt170 := transfer sound155 15 verify170

def pt185 : State := ⟨185, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x2e4e058a10001d87879030002c8bd4e970001c6cd454a0002adac9bbe0001b5c8c184000293a3ca5f0001a5668baf00027a9b6e7c0001959456ed00026284720b0001866d265700024b5842bd000177d6413c0002350e2317000169cc0a6900021f9d084e00015c47a3fd00020afcbb6100014f4562760001f725993d000142b8a7a70001e40f9a580001368dc8b20001d1b38ddb00012aeb9b3e0001c00a670200011fc39af90001af0d2e4700011504fb6300019eb5678c00010aaecfab00018efcc3bd000100b66ec900017fdd2f820000f71e2e1d00017150d2f70000ede540b50001635219570000e5058761000155dbd3990000dc7976de000148e84e480000d43f69fd00013c72cf820000cc53af8e000130768ec70000c4b54c6b000124ef528c0000bd604ec9000119d7ca810000b651949600010f2c262d0000af85522f000104edb2e30000a8f33e270000fb0d6fb00000a2a761b80000f18d343500009c97019f0000e869571d000096c021680000df9e6c6f00009122b2d60000d728e51d00008bbb59560000cf05902900008683acfe0000c732334000008181a4280000bfa9ee2d00007cad4c130000b86ae6fb00007807808a0000b1723dad0000738fa2830000aabd4c1c00006f4361290000a4497e9300006b1e1c2500009e1459cb00006717e8900000981b7d3c00006342ad690000925c9e5a00005f91aa6f00008cd5831c00005c040695000087840ef3000058986ae8000082664fbf0000554d9d8300007d7a1dd50000522167f0000078bdb00200004f144a3f0000742f33d200004c24161400006fccebb10000494f336400006b95536100004692d904000067867609000043f3df3d0000639ef4510000416dd15400005fdd4cb900003efe321000005c4010d500003ca712e6000058c5e4d400003a6608f20000556d63010000383b66270000523552b30000362463dd00004f1c6cd500003422664000004c2186570000323399c0000049437e12000030574464000046813c2600002e8cb6e0000043db6dc700002cd2f1140000414d836f00002b297c3900003ed8561700002990481e00003c7af0fe000028060f9b00003a346f810000268a6df300003803f22c0000251c982a000035e8a463000023b8f64c000033e1c1b40000226662e6000031ee704f0000212094320000300dfcc000001fe6db3d00002e3faf7700001eb6a97b00002c82d88900001d92f0e000002ad6cd1b00001c7a28360000293afc5a00001b6c53f6000027aea66e00001a68cc33000026314a260000196ec111000024c24e070000187e149a000023612d6c00001796664b0000220d5efe000016b71d70000020c66046000015e0610800001f8bb78c000015115f0900001e5cecc70000144a457c00001d3989d00000138a729600001c21256e000012d1877900001b1352420000121fc05700001a0fa9b1000011748d9500001915e63c000010cfd036000018256ebf00001030f73d0000173e055000000f9801ea0000165f571d00000f04d0c00000158906d500000e763031000014bac75700000ded08c8000013f44b8200000d69b52600001335475900000ce9c7ca0000127dd91f00000c700bff000011ccea7600000bfaadce00001122a3cc00000b89c5e10000107ecc9d00000b1d18af00000fe1175000000ab45d0e00000f494ec300000a4f7e6100000eb73a93000009ee41ba00000e2aa39000000990c13900000da354d600000936c40400000d211b9a000008e0128d00000ca3c6460000088c4a7000000c2b25c20000083be51600000bb70ba2000007ee571000000b474e57000007a3ce4400000adbc2c50000075bc9a200000a7440720000071675ec00000a10a049000006d3daf7000009b0bec000000693a264000009547e6a000006558b7b000008fba8cd0000061a1373000008a62782000005e0cf7a00000853da79000005a99e2700000804a2cd00000574868e000007b862d5000005414eb40000076eff850000051006c9000007285d8a000004e084ea000006e45d6e000004b2323a000006a2e8bb000004862ac700000663e73c0000045bc50200000627414b00000432f011000005ece0040000040ba0d9000005b4adb8000003e5c0d60000057eb3a8000003c133bd0000054a9fa50000039e0df6000005187e3d0000037c1dc5000004e83b9d0000035b8cac000004b9c6ef0000033c2cb60000048d0e740000031df8b500000462026300000300b57b00000438909d000002e4adde00000410aa68000002c99ebb000003ea4166000002af9f9e000003c54b7f000002968b84000003a1b1cd0000027e730e0000037f6c74000002672e290000035e6d1100000250c95e0000033ea8360000023b421a0000032013b4000002267f0c00000302a0b8000002127be7000002e6467d000001ff292a000002cafa20000001ec97d4000002b0b19c000001da6f83000002976331000001c936840000027f05d7000001b8a3d8000002678fc2000001a8a93200000250f91c0000019942210000023b38d00000018a605c0000022647940000017c181e000002121daa0000016e355b000001feb2ba00000160f247000001ec0036000001542fc5000001d9ff8300000147e476000001c8b36a0000013c0a7e000001b801a8000001309b25000001a7edf90000012597540000019874c60000011af655000001898c1100000110c1ac0000017b30af00000106ea1c0000016d5de1000000fd6e88000001600d4f000000f441ab000001533adb000000eb744700000146e1b9000000e2f5520000013afd67000000dac4cd0000012f89ac000000d2e4760000012481d1000000cb4d9d00000119e274000000c3e7a00000010fa76f000000bcd13c00000105cce9000000b606e0000000fc4f8c000000af7c9b000000f32bbf000000a92fb8000000ea5df7000000a31e9f000000e1e3510000009d402a000000d9b85d000000979edc000000d1dab60000009230b0000000ca46dc0000008cf1da000000c2fa5a00000087e5d2000000bbf2a2000000830604000000b52d1b0000007e54a8000000aea81900000079d0ec000000a85f88000000757780000000a251e90000007146530000009c80800000006d3dc700000096e2440000006958850000009178b40000006599650000008c41fd00000061fd00000000873c070000005e7bb800000082653c0000005b20090000007dbb8300000057e116000000793d8500000054c39700000074e99500000051b7cb00000070bdca0000004ed3580000006cb9320000004c09bd00000068d9ed00000049550b000000651eee00000046baee000000618659000000443ab40000005e0fbb00000041d2a00000005ab9420000003f7e930000005781980000003d41ae0000005468600000003b18dd000000516c330000003904c40000004e8b280000003702290000004bc4de00000035135e0000004918320000003333dd00000046847b00000031649e0000004408ff0000002fa90500000041a40d0000002dfe630000003f558c0000002c5ebd0000003d1c260000002ad1760000003af7a800000029509500000038e7fb00000027df2000000036ea65000000267ae800000034fef10000002523ac00000033254400000023d452000000315ca30000002295d10000002fa4560000002162740000002dfc10000000203ac90000002c63040000001f1d890000002ad8a80000001e091c000000295c8d0000001cfedc00000027edca0000001bff00000000268c7b0000001b045b0000002537c50000001a16d800000023eede00000019317000000022b1ee0000001852bb00000021802e000000177d830000002059a200000016afd00000001f3d1200000015e8ef0000001e2aff0000001529bf0000001d224f0000001470c60000001c233600000013bf0e0000001b2d4a00000013130f0000001a3fd6000000126c7d000000195ad700000011cc63000000187e0000000011312b00000017a8e200000010995500000016dbe60000001009c50000001615960000000f7f890000001556110000000ef8a8000000149d8e0000000e76f900000013eb610000000dfa9b000000133f680000000d829100000012997c0000000d0eec00000011f9580000000c9f0f000000115eda0000000c327400000010c9bc0000000bca800000001039ee0000000b65550000000faf040000000b04580000000f29020000000aa6850000000ea7800000000a4c100000000e2aa700000009f4810000000db22b00000009a0390000000d3dda000000094eff0000000ccd8600000009006e0000000c60e400000008b3840000000bf861000000086a3d0000000b93510000000822790000000b31bd00000007de6e0000000ad387000000079cb40000000a78a0000000075c850000000a20ff000000071ef800000009cc2200000006e350000000097a2000000006a9c1000000092b2700000006725b00000008dea6000000063ce80000000894da0000000608e9000000084d8700000005d6d900000008089c00000005a64900000007c6270000000577730000000785d7000000054a4e0000000747b2000000051e4d000000070be300000004f47200000006d1e600000004cbc30000000699c500000004a4c50000000663b9000000047f00000000062fa3000000045aeb00000005fcfe00000004377d00000005cbfd0000000415c5000000059d1800000003f517000000056f8200000003d5c600000005438700000003b78a0000000518b6000000039a1500000004efcc000000037d7f00000004c8100000000361da00000004a1a7000000034731000000047c46000000032d1400000004585200000003144100000004359a00000002fc070000000413e600000002e4a700000003f31e00000002ce4f00000003d3a700000002b87a00000003b52c00000002a36d0000000397ba000000028efe000000037b41000000027b3d000000035f8c0000000268850000000344a60000000255c4000000032ac70000000244820000000311db0000000233ce00000002f99600000002237900000002e2540000000213d300000002cbc300000002045000000002b5ca00000001f53d00000002a03e00000001e69f000000028b5d00000001d88e00000002778600000001caca00000002641f00000001bd3a0000000251a200000001afe5000000023f9100000001a348000000022e0e0000000196fe000000021d5a000000018b2d000000020ce3000000017fdf00000001fcc900000001750b00000001ed34000000016ac900000001de4a0000000160e000000001cf9a0000000156d000000001c142000000014d4200000001b38600000001443000000001a62b000000013b830000000199720000000132f9000000018d1c000000012aa900000001811e00000001230c000000017596000000011b82000000016adc0000000113f500000001600f000000010d11000000015593000000010609000000014b5100000000ff1100000001418200000000f81700000001381a00000000f12e000000012e9e00000000ea690000000125ae00000000e422000000011cda00000000ddbb00000001145f00000000d750000000010bf100000000d1b00000000103ce00000000cc3000000000fbae00000000c6d400000000f3d900000000c18300000000ec0d00000000bc7900000000e46400000000b7fd00000000dcd000000000b35400000000d58300000000aebf00000000cee700000000aa1d00000000c8aa00000000a59d00000000c2b000000000a18000000000bcfa000000009da000000000b7fc00000000997a00000000b2e30000000095b000000000ade300000000921900000000a8d1000000008e9800000000a42a000000008af8000000009ff8000000008774000000009bb90000000083cf00000000977100000000808000000000939c000000007d2c000000008fe70000000079da000000008c2500000000767100000000885c00000000732e00000000848d000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify185 : check (it pt170 15) pt185 = true := by decide +kernel
theorem sound185 : Sound pt185 := transfer sound170 15 verify185

def pt200 : State := ⟨200, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x2b6e75d910001b8cf74af00029c85a8ec0001a8553912000283251c3b00019876610200026abbea350001892eb853000253431eb600017a6d8e4500023cac95aa00016c4b993b000226f226da00015eb047bd0002120ba165000151981e400001fdf08ba4000144fc99f30001ea9932bf000138daa4180001d7fe6e6000012d260b760001c618b814000121ccde7e0001b4e1527c000116f30ce10001a451a27000010c8b26600001946320040001028597b70001850fb7940000f8e1543c000176517f4d0000ef9482af00016822c57f0000e6a154aa00015a7e100c0000de06f6e000014d5e23d10000d5bff170000140be25160000cdc6c44300013498bbff0000c61a0f80000128e97a510000beb688ff00011dabe4860000b79afbf6000112dc05140000b0c4030800010874e0ca0000aa2e6daf0000fe72e4530000a3d6e4310000f4d748b700009db5aac90000eb93fc40000097d5e1490000e2aab99a0000922da0590000da18123600008cbaeda20000d1d8d0f50000877dbfc40000c9e99fac0000827320ce0000c247808b00007d94dc0e0000baf05cfd000078e89dbc0000b3dfa2e00000746714130000ad1395f400007010da4b0000a689848000006be576d90000a03ef2b2000067e2d83100009a31763f000064047dae0000945ebbab000060432d0d00008ec4887600005caf832f00008960b6b00000593da50e000084312fe4000055ecce9700007f33f976000052bbac3a00007a67405500004fa9192c000075c8ff6d00004cb3234c000071578a09000049da1e7700006d112aea0000471c118e000068f4404e00004477919d000064ff5e5b000041e9e2c000006130af4100003f77a60a00005d86e9b600003d1ca99e00005a00a44000003ad693570000569c8728000038a768c4000053594c3f0000368cd16a00005035a41f00003487222800004d30696700003293ca1b00004a4869ce000030b406a40000477c8cb800002ee62079000044cbc2e700002d297d3700004235064200002b7d628c00003fb8f95c000029e0ef3100003d53552800002853b8bb00003b04e516000026d5a78d000038ccc3b8000025658ef6000036aa1adc000024031a2f0000349c18ff000022ad876e000032a1f6af000021617745000030bafb9a00002025533300002ee65b8500001ef5158800002d236e1000001dd021c900002b71875400001cb41133000029d0024a00001ba3a2fa0000283e3e9600001a9d66fc000026bbb485000019a169f700002547b02e000018af0bba000023e1b864000017c58546000022893d3f000016e4bc720000213dc22b0000160c5f5800001ffec6700000153bd3b000001ecbcfa50000147346f900001da46bac000013b1f4c800001c8829ea000012f8017100001b769b8d00001244d85100001a6f5dd0000011981d81000019720a1a000010f2126a0000187e40490000105224d900001793bf1b00000fb83ec0000016b1f6f300000f23db45000015d8addd00000e94f67400001507962700000e0b713c0000143e584500000d862fd40000137cabf600000d060a47000012c248d800000c8b56450000120ee7ae00000c13cef400001162a50600000ba21301000010bc7b9a00000b3467fd0000101c914100000acae5bf00000f82b11600000a6558b900000eee925200000a03794500000e600308000009a5331800000dd6ce5a0000094a52c600000d52c09e000008f2f0fb00000cd3a81f0000089ed62800000c59552c0000084dcd2f00000be39962000007ff7f8400000b72487b000007b45f5a00000b0536f70000076be41400000a9c3dd50000072639da00000a3734a3000006e2e823000009d5f546000006a21d65000009785b2700000663da140000091e44d500000627cfd5000008c796df000005edc3a1000008741e10000005b628af00000823c55f000005809e7b000007d66ec20000054d03e20000078bfd4f0000051b623600000744553a000004eb8139000006ff5d06000004bd6d4e000006bcfb1a00000491009d0000067d11d100000465adb80000063f8c390000043c800700000604537c00000414db5a000005cb5192000003eeac940000059470fc000003c9e9e80000055f9d5e000003a67f3f0000052cdf7000000384504b000004fbe9cd000003637214000004ccc87c00000343b5900000049f68ae00000325417900000473bac400000307ea0e00000449adea000002ebab39000004213376000002d04b7d000003fa3a46000002b61351000003d4b49c0000029cc353000003b094f200000284722c0000038dd1eb0000026cfb840000036c55e4000002566fe30000034c199000000240ab050000032d0f680000022bb7d70000030f2cb900000217926d000002f267f10000020423eb000002d6b325000001f169ab000002bc061f000001df5460000002a2569f000001cdf35f000002899b4c000001bcf40300000271cb01000001acd4ef0000025add3c0000019d508700000244c8c40000018e5ab80000022f86520000017fef4d0000021b0d410000017201010000020756d900000164a2ad000001f45bcc00000157a2f6000001e214360000014b3885000001d07a0b0000013f4586000001bf86f000000133c1d9000001af3da300000128a80f0000019f85550000011df1a10000019061ad000001139fa200000181cf3800000109aafe00000173c49f000001001c1b000001663eeb000000f6e4ef00000159399a000000ee03a10000014caed2000000e56b05000001409a8d000000dd2b1100000134f872000000d534c300000129c424000000cd87f60000011ef9ac000000c626810000011494b3000000bf09f70000010a9201000000b81ae200000100edae000000b175ed000000f7a41c000000ab1864000000eeb234000000a4f717000000e614860000009f0f2c000000ddc7c8000000995f54000000d5c94700000093de8e000000ce15bc0000008e96c4000000c6aafc000000897eba000000bf859f000000849369000000b8a3750000007fd810000000b201de0000007b4689000000ab9ea700000076e029000000a5783800000072a4b50000009f8aab0000006e90b600000099d4940000006aa26900000094572d00000066d9a00000008f09e60000006331ad00000089ee2b0000005fadf10000008502530000005c4a9100000080445600000059005f0000007bb2c000000055d97d000000774ba100000052cde8000000730db20000004fe14c0000006ef74a0000004d05230000006b06cb0000004a4db2000000673b2800000047af6f0000006392af000000452531000000600c5d00000042b3740000005ca67c000000405a0900000059609a0000003e177a0000005638fd0000003be7b5000000532e6e00000039cd5600000050408c00000037c5910000004d6e0e00000035d1140000004ab51800000033ed4400000048155e000000321c75000000458dcf0000003059dc000000431dc50000002ea6cf00000040c4900000002d06210000003e809f0000002b74aa0000003c51de00000029ee200000003a36fa000000287870000000382fd8000000270ebc000000363c5200000025b34b0000003459de00000024645800000032887d00000023221e00000030c7ed00000021e6ef0000002f175f00000020bb1d0000002d76410000001f998a0000002be4410000001e835e0000002a60a20000001d76eb00000028ead60000001c72f90000002782810000001b788f0000002626bb0000001a87f700000024d7ad000000199c3800000023948900000018bc4e000000225c8400000017e3fa000000212fc8000000171227000000200da20000001649650000001ef60c0000001587a10000001de7dd00000014cc640000001ce39f0000001418530000001be83b0000001369cc0000001af5df00000012c2540000001a0c35000000122008000000192a8f0000001182fa0000001850df00000010ec04000000177ee600000010597000000016b43b0000000fca1000000015f1480000000f42870000001534980000000ec024000000147e590000000e411c00000013cebc0000000dc6cb0000001325150000000d512600000012815a0000000cdfa400000011e3560000000c724a000000114ac50000000c089e00000010b78f0000000ba2030000001029760000000b3fe70000000fa05b0000000ae0270000000f1be50000000a84620000000e9c210000000a2b8a0000000e209400000009d5e50000000da96700000009831f0000000d36600000000933870000000cc77800000008e6a70000000c5c09000000089c070000000bf4650000000853560000000b9078000000080df80000000b2fed00000007ca130000000ad29b00000007895a0000000a7899000000074ade0000000a219b000000070e0d00000009cdd600000006d380000000097c91000000069ad8000000092e1800000006646900000008e271000000062fbe00000008993a00000005fcd200000008526800000005cb39000000080e10000000059beb00000007cc18000000056dd4000000078c38000000054128000000074e8a00000005163300000007131400000004eca600000006d99000000004c50300000006a1bc000000049e5b000000066c1000000004795600000006381f0000000455970000000605f600000004336d00000005d5230000000411c900000005a65400000003f1b800000005793400000003d28d000000054d2d00000003b4cb0000000522c500000003981100000004f9bc000000037be900000004d25b00000003608100000004abf40000000346250000000486d8000000032ccb0000000462c40000000313da00000004403d00000002fc0c000000041e9a00000002e4df00000003fe0700000002cebd00000003de5a00000002b94d00000003bfea00000002a45a00000003a27b000000029040000000038610000000027cc3000000036a63000000026a03000000034f65000000025833000000033577000000024682000000031c7900000002360900000003044700000002263d00000002ecbb00000002168e00000002d65a00000002077700000002c05800000001f86300000002aadb00000001e9ea0000000295dd00000001dbe300000002818400000001ce2f000000026e5500000001c0c1000000025b7400000001b37700000002496d00000001a6a50000000237d4000000019a870000000226fb000000018eb900000002169c00000001839b0000000206800000000178b700000001f6b2000000016e7e00000001e7780000000164b700000001d8e5000000015b2b00000001ca6c00000001514d00000001bc4e00000001485200000001aec3000000013fa700000001a1cf00000001372100000001956a000000012ee800000001895c000000012725000000017da6000000011fb300000001728e00000001183f00000001681a000000011104000000015d84000000010a5f00000001531a00000001037500000001491b00000000fc8f000000013f7e00000000f5a100000001363400000000eef4000000012ccd00000000e8520000000123e700000000e233000000011b1800000000dbea0000000112ac00000000d5bb000000010a4d00000000d06600000001022a00000000cb1000000000fa1900000000c5d500000000f24400000000c09300000000ea7800000000bbba00000000e2cf00000000b79400000000db4a00000000b2f000000000d41f00000000ae7100000000cdb200000000a9cf00000000c79100000000a57000000000c1c000000000a17a00000000bc2c000000009d9d00000000b79300000000997700000000b2880000000095b000000000ad9500000000921900000000a88f000000008e9800000000a406000000008af8000000009ff2000000008774000000009bb60000000083cf00000000977000000000808000000000939c000000007d2c000000008fe70000000079da000000008c2500000000767100000000885c00000000732e00000000848d000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify200 : check (it pt185 15) pt200 = true := by decide +kernel
theorem sound200 : Sound pt200 := transfer sound185 15 verify200

def pt215 : State := ⟨215, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x28f061cb700019d525ad80002762a303e00018de0e22900025e40841d00017f01005a0002473fdcd0000170aec55300023121ae49000162da8a1000021bd8a64a0001559b7ba90002075ef86b000148da933f0001f3acedbd00013c94aa190001e0ba8a81000130c370e80001ce808ebd000125641d580001bcf83c4a00011a6b57930001ac1a7cdf00010fc81d9700019be0f7350001059c273900018c4572a50000fbdb082b00017d41c8270000f2760e5d00016ed03e9b0000e96c2e2c000160eb43ee0000e0b455c30001538d7b2d0000d8507ea4000146b1bbc80000d03fceaf00013a53185e0000c87d47c400012e6cfd4d0000c103c594000122fa62430000b9d1da15000117f71aec0000b2e482bb00010d5eee510000ac3aaed00001032e21990000a5d10e650000f960034c00009fa4b7e30000eff13552000099b28a550000e6e2df07000093f342ed0000de27be3e00008e7141670000d5c174950000892359bd0000cdacc64500008407a5c90000c5e6adcc00007f1e0f390000be6c067300007a63e77e0000b739ff04000075d34d930000b04e9feb00007171958a0000a9a59ab700006d37e3df0000a33d4d0000006926d6d400009d132d140000653de41500009724e3fa0000617b2536000091702b4d00005dda6f3000008bf2d1e200005a54e981000086aabe11000056fa287000008195e9fb000053bf1e3600007cb25e09000050a3095f000077fe3cef00004da4a42000007377ceb300004ac2e80500006f1d2c25000047fc071500006aecc15e000045504884000066e4f259000042bdd15300006304357c000040434ec100005f4933fa00003dde38a300005bb2330800003b92d72d0000583dfc460000395d42fb000054eb3b0b0000373b4e90000051b8ab650000352eca5300004ea51a0200003335982c00004baf4ae90000314ff86e000048d6299c00002f7b8e2e00004618958600002db97b6400004375864600002c082080000040ebfc6600002a66f41a00003e7b0105000028d54d1200003c232d85000027525194000039e07951000025dd9c50000037b3a49b000024771f650000359bd7400000231dbe1900003398476c000021d12bba000031a82f6000002090a52500002fcad33d00001f59038300002dff855100001e30590000002c45851a00001d12d84800002a9c342300001bffe7e400002902f04500001af54c99000027791def000019f5a079000025fe2618000018ff86530000249188e9000018130a57000023329cb90000172f92f5000021e0ef5900001654663a0000209bf9150000158171cf00001f634479000014b6613900001e36583f000013f2a63800001d14c11100001336690500001bfe134e00001280f35d00001af1e4cd000011d26d53000019efcd050000112a3f1d000018f76efe0000108818690000180869df00000fec371c00001722633700000f561567000016451d8a00000ec59d5900001570117200000e3a4dc9000014a3086300000db424f7000013ddb91800000d3305de0000131fd12200000cb5e981000012690c5500000c3d96bb000011b9269700000bca5e590000110fdcbd00000b5a1f8a0000106d49bb00000aef515500000fd0771700000a8857f000000f39888d00000a25418c00000ea84c4f000009c5e06f00000e1c7dc300000969f65500000d95edcb000009116d3100000d146aa0000008bc134400000c97c3910000086a01b900000c1fc9b40000081b033300000bac5027000007cee8c400000b3d2b10000007855cf800000ad230d90000073ecb7100000a6b3867000006fab55b00000a081ce0000006b947c2000009a8b8250000067a0ab20000094ce64c0000063d2be9000008f484d500000602ad4e0000089f742b000005ca44260000084d9a7d00000593b9f1000007fec7910000055f7d5a000007b2e7850000052d313900000769de1e000004fcb65000000723901f000004ce12fd000006dfe331000004a114500000069ebf4900000475c57d000006600c3d0000044c041700000623ae2e000004234dc9000005e99152000003fc9c99000005b1a033000003d75c820000057bc60d000003b37b4100000547ee8c00000390eff70000051606760000036fa79e000004e615fa0000034f87ec000004b7d41e00000330a4120000048b4c2500000312d0de000004606c6a000002f630a7000004372629000002da9b580000040f698f000002c00e31000003e928a9000002a6537c000003c453680000028dae49000003a0dcd400000275e2b70000037eb8300000025f06280000035ddc9b00000248f7030000033e35b100000233c4f50000031fbc8d0000021f4c0a00000302646c0000020b970c000002e62347000001f8a42e000002caf00c000001e65df1000002b0bd9e000001d4c0bf00000297843c000001c3bec00000027f3a36000001b365e600000267d6cd000001a3683200000251515a000001943db90000023ba1ce00000185a4b000000226bf720000017791b900000212a3810000016a00f8000001ff45c30000015ce58b000001ec9fde000001505176000001daaafb0000014415ed000001c95f8e00000138667b000001b8b8080000012d27d3000001a8ae340000012251570000019944dc00000117de140000018a64680000010dc8950000017c106a0000010412020000016e45a8000000fab32d00000160fb37000000f1b44b000001542e65000000e906c900000147dae6000000e0a9bb0000013bfb35000000d8918e000001308b7d000000d0ccee00000125879e000000c94dc90000011aeb86000000c213e600000110b379000000bb20a000000106db5e000000b46d55000000fd601e000000ade4c6000000f43e29000000a7a245000000eb71ed000000a1a2d3000000e2f8910000009bdc8c000000dacee1000000964c75000000d2f1a200000090f073000000cb5e7d0000008bc0b8000000c4122f00000086c6e8000000bd0ab600000081fa5d000000b644db0000007d5809000000afbe8300000078e23e000000a97544000000749432000000a36706000000706ec50000009d92490000006c723f00000097f359000000689a670000009288dd00000064e55a0000008d53fb000000615424000000884c990000005de1e90000008374140000005a90c50000007ec8d4000000575e9d0000007a48fe00000054445500000075f32c000000514b4a00000071c5850000004e6be20000006dbed70000004ba99800000069dd9700000048f6c30000006620360000004666990000006285ba00000043ee320000005f0c8500000041882d0000005bb3a90000003f393c0000005879830000003d014c000000555da40000003adf50000000525e7400000038cec40000004f7ac800000036d23f0000004cb24400000034e7020000004a03b0000000330e59000000476d4d00000031456500000044eed00000002f8e730000004287390000002de5070000004035ef0000002c49fd0000003dfa470000002ac0630000003bd2c800000029457600000039bf5900000027d47f00000037bec400000026735300000035d0e4000000251d6000000033f59d00000023d4f2000000322a7f000000229905000000306f8e0000002168700000002ec490000000203e410000002d28be0000001f22d90000002b9b910000001e11080000002a1cb40000001d09d600000028ab7f0000001c0bf90000002747600000001b164d00000025f0060000001a29c100000024a49500000019462e0000002365320000001866de0000002231210000001792d400000021079700000016c5ee0000001fe8cd00000015ff200000001ed3fd0000001541430000001dc93e000000148a060000001cc76600000013d8b40000001bcefc000000132e1f0000001adefb0000001288b600000019f78d00000011e9b500000019186400000011500e0000001840d600000010bb120000001770dd000000102be800000016a8370000000fa0f500000015e67d0000000f18f5000000152c180000000e985c0000001477a20000000e1d0b00000013c94d0000000da47500000013214a0000000d3031000000127ef30000000cc08700000011e2410000000c54a8000000114af90000000becbe00000010b8e70000000b8878000000102bed0000000b271e0000000fa3c50000000ac9c00000000f20620000000a6eca0000000ea1710000000a17700000000e26ee00000009c2e60000000db07b00000009718b0000000d3e240000000922f00000000ccfd700000008d7380000000c655c000000088ded0000000bfe480000000847060000000b9ab20000000802000000000b3ad000000007bfdd0000000ade00000000077ef00000000a846b0000000741220000000a2dde0000000705a600000009da3f00000006cb7c0000000989b10000000693ad000000093b77000000065dc200000008f0030000000629ac00000008a73000000005f7500000000860a100000005c69f000000081c7700000005976700000007daa8000000056a45000000079b04000000053e2f000000075d7200000005137d00000007220d00000004eaa000000006e8a500000004c31a00000006b10f000000049d42000000067b4d00000004786c00000006478800000004553e00000006154f00000004331b00000005e4c800000004128600000005b5be00000003f27500000005888300000003d3bd000000055cda00000003b5fe00000005323100000003996f000000050923000000037dcc00000004e1850000000362bc00000004bb6800000003489d00000004962f000000032f5c0000000472260000000316f9000000044f2500000002ff0a000000042d8e00000002e821000000040d0600000002d1e200000003ed7000000002bc9700000003cea800000002a81200000003b10e0000000293ed00000003946e00000002808a0000000378b8000000026e04000000035db1000000025c4000000003438c000000024b4e000000032a5c000000023a4900000003120b000000022aa400000002fa72000000021b6500000002e383000000020c1800000002cda400000001fd7400000002b81800000001eeeb00000002a30d00000001e0d2000000028e7a00000001d31c000000027aa600000001c5da0000000267fe00000001b8ad00000002558c00000001abb10000000243f0000000019f7a0000000232b30000000193e60000000222370000000188a200000002121d000000017dd600000002024200000001736700000001f2b200000001699200000001e3b4000000015ffc00000001d5570000000156c600000001c715000000014d5400000001b92a00000001447800000001abd0000000013c21000000019f440000000133d800000001932a000000012bbe00000001875e0000000124a0000000017bde000000011d410000000170f90000000115e70000000166a3000000010f24000000015c2b00000001088e0000000151df0000000101c20000000147ef00000000fafa000000013e6900000000f40c00000001353500000000ed9b000000012bdd00000000e74400000001230600000000e125000000011a3700000000dafa0000000111da00000000d52c00000001098a00000000cffd00000001016700000000cace00000000f96500000000c5a800000000f19000000000c06f00000000e9c400000000bbb000000000e21b00000000b79400000000daa500000000b2f000000000d3a700000000ae7100000000cd6400000000a9cf00000000c75a00000000a57000000000c19c00000000a17a00000000bc1d000000009d9d00000000b79300000000997700000000b2880000000095b000000000ad9500000000921900000000a88f000000008e9800000000a406000000008af8000000009ff2000000008774000000009bb60000000083cf00000000977000000000808000000000939c000000007d2c000000008fe70000000079da000000008c2500000000767100000000885c00000000732e00000000848d000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify215 : check (it pt200 15) pt215 = true := by decide +kernel
theorem sound215 : Sound pt215 := transfer sound200 15 verify215

def pt230 : State := ⟨401, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x18c81c25b0000e6e2ed5a00017d85a0380000de4e4ef800016f1b1bff0000d609c9100001613cacfe0000ce1413e6000153e671a40000c664ed0300014710a2f90000bf06306600013ab73b620000b7ef93f200012ed5d3a60000b11c16e400012367b01c0000aa8a10ad0001186876170000a435b07f00010dd4198b00009e1b8c4f000103a65a8e0000982f2e000000f9db68130000928687850000f06f854500008d187a7d0000e75f00e9000087dd2f290000dea66b13000082d554ee0000d6426a8000007df96ac50000ce2fc7320000794cf8040000c66b67f7000074cf363b0000bef256db0000707b46b20000b7c1d5c000006c514ade0000b0d6de4e0000684efeb30000aa2f09c20000647223de0000a3c7ae72000060bab0b900009d9e89a400005d2718f4000097b0cadd000059b4da88000091fc738300005663f2bf00008c823dfb0000532e2d4c0000873a29090000501b7eb000008225349100004d25bc3300007d416f2900004a4adc270000788d08890000478c6723000074061d5a000044e8177d00006faafc720000425b0ef500006b7a775600003fe8817000006771f51e00003d8bd188000063907bf100003b461a2f00005fd484bc00003916497a00005c3ca6e0000036fbf402000058c79903000034f45bb900005573e5f5000032fc08950000524054d70000311b17bd00004f2baaeb00002f4c8e2b00004c34bc9200002d8eb9a40000495a6c6d00002be1a4140000469bb1c800002a43ff6d000043f7670a000028b600c20000416c998e00002736bc2100003efa514c000025c5c0d000003c9fa10b00002461cc5400003a5bba7700002309c2ca0000382d92e4000021c0554c0000361470590000208298200000340f859c00001f4fa2bc0000321e195d00001e2924df0000303f635d00001d0cf36500002e72a95d00001bfc18be00002cb742e300001af4644500002b0c8881000019f72a3900002971d3ec0000190370f6000027e68d790000181899590000266a2215000017369d39000024fcf0ba0000165ca69e0000239c86710000158aab9700002249593a000014c09f9a00002102e67b000013fe087b00001fc8b46a00001342678100001e9a4be10000128dd99c00001d773b98000011ddeae700001c5f21d000001136871900001b517f46000010957e4400001a4df55a00000ffa612700001954260f00000f63e31500001863b16100000ed3ac470000177c3b2900000e48aa250000169d77ca00000dc308c1000015c6fffb00000d4271cb000014f8901a00000cc6a4bf00001431d62400000c4f4d02000013728b9100000bdc3181000012ba671b00000b6d836100001209235a00000b02c89c0000115e813800000a9c0170000010ba401600000a391dc60000101c1de9000009d9e12f00000f83e4410000097de8c000000ef159ef00000925773f00000e644606000008d03c9c00000ddc85ca0000087e337b00000d59c50f0000082f074900000cdbe44c000007e2e22d00000c62b6a7000007996de900000bee0ae000000752320800000b7db7d20000070dcad100000b119455000006cc566400000aa978ed0000068c6c7900000a45764e0000064fba0c000009e4f33c000006151c32000009880743000005dcaaa90000092e9460000005a639b0000008d870e300000571e5740000088580240000053f68ac00000835a3f90000050eb6e2000007e8bf7d000004dfd2bd0000079eb4c5000004b2c336000007576a4a00000487542100000712c4960000045d518b000006d0abae00000434fdf900000691062c0000040e0f7600000653bc1c000003e8a26200000618b6be000003c4687a000005dfe19d000003a18e0a000005a9274f000003800ce60000057474d00000035fba7100000541ba5d000003408b2f00000510da5300000322a4e9000004e1c8b700000305d264000004b4743a000002ea186500000488cd00000002cf52e10000045ec1bd000002b585e100000436444f0000029ca2100000040f45fa00000284ae43000003e9b5950000026d3d32000003c586ac000002570270000003a2ad3d00000241a83b000003811c010000022d146e00000360c69b00000219428400000341a10100000206163700000323b244000001f3988700000306cafc000001e1c362000002eaf30c000001d087b1000002d0206f000001bfefd2000002b64972000001aff5700000029d64b8000001a0a7e400000285698c00000191cf110000026e4edf00000183940b000002580c6500000175d388000002429a0a000001689c510000022df38e0000015bcae90000021a0ba80000014f7c1900000206dddd0000014385ec000001f4631a0000013800f7000001e294a70000012d078e000001d16d3b00000122705c000001c0e4ea0000011837e5000001b0f6a10000010e5685000001a19cdf00000104d63300000192d267000000fb8924000001849128000000f2ab8a00000176d4c0000000ea1f060000016997e4000000e1c6c90000015cd60c000000d9e093000001508a85000000d23ca900000144b144000000cae622000001394657000000c3c1b40000012e44ae000000bceebe00000123a928000000b65bde000001197004000000b0043a0000010f9aa2000000a9bf1d000001061afa000000a3c7d4000000fcf2c70000009e16b5000000f4205b000000989888000000eb9dfe00000093513d000000e36a550000008e37fe000000db8275000000894cdb000000d3e35a000000848954000000cc8a1a0000007fe352000000c574910000007b69e5000000bea022000000771e51000000b80a770000007306c8000000b1b0ff0000006f14f2000000ab923a0000006b3c57000000a5ab38000000678c300000009ffa9100000063fe5f0000009a7db3000000608d200000009533660000005d3c6c0000009018d90000005a07740000008b2d3a00000056ec2e000000866e2800000053fadd00000081da6300000051239e0000007d6ff20000004e6056000000792da60000004bb33f0000007511f30000004920b8000000711b6900000046a60f0000006d494d000000443dee00000069994900000041ec1a000000660a430000003fb382000000629da80000003d8e240000005f4d8e0000003b77980000005c1b93000000397866000000590622000000378b82000000560cc000000035ab9a000000532dbe00000033dd230000005068a7000000321ac80000004dbc46000000306b2e0000004b27dd0000002ec7e600000048aa840000002d3a7900000046438a0000002bba7100000043f1e10000002a460800000041b4e600000028df9a0000003f8bda0000002784320000003d761f0000002634a90000003b72f300000024f1010000003981ad00000023ba7800000037a1cf00000022906500000035d2d3000000216f0b00000034133900000020569e0000003263430000001f4b1600000030c2210000001e43bd0000002f2f530000001d46f60000002daa870000001c552c0000002c32b80000001b6b050000002ac7f50000001a870000000029697300000019aeba00000028172500000018ddba00000026d0c2000000181138000000259503000000174ada000000246387000000168dc8000000233cab00000015d535000000221f8c000000152455000000210bfe0000001479c10000002001f100000013d54c0000001f00960000001334f80000001e0803000000129b170000001d17ad0000001206310000001c2f0f0000001176a50000001b4e8700000010e92b0000001a754c00000010616f00000019a3050000000fe0a500000018d7f80000000f623b00000018136e0000000ee8200000001755ad0000000e7403000000169dcb0000000e01eb00000015ec1c0000000d96ca0000001540200000000d2bb70000001499bc0000000cc41800000013f8ea0000000c610b000000135d400000000c005300000012c68d0000000ba57a0000001234e20000000b4a8d00000011a7de0000000af27f000000111fda0000000a9e6d000000109be60000000a4db5000000101bf000000009fd9b0000000fa05f00000009b17e0000000f28a100000009675c0000000eb4ad0000000922230000000e446c00000008db520000000dd7c40000000899bd0000000d6e9800000008583a0000000d08b9000000081bae0000000ca62100000007dddd0000000c46a400000007a4540000000bea2b000000076ab40000000b907900000007333f0000000b39b000000006fdb00000000ae5b000000006cab90000000a946500000006974c0000000a457a0000000667a500000009f8f700000006367600000009af110000000608fb00000009673d00000005dc010000000921ab00000005b0d800000008de4a0000000587de000000089ce3000000055ebc000000085da10000000537c4000000081fff00000005129f00000007e46100000004ef5000000007aa9f00000004cbda00000007728200000004aa49000000073c260000000489b8000000070780000000046b9600000006d45f000000044d2c00000006a2c70000000430c20000000672bf00000004141e00000006442900000003fa160000000616ef00000003df3900000005eb1300000003c57300000005c0a300000003abd6000000059752000000039434000000056f3c000000037c7c0000000548400000000364e900000005228e000000034eac00000004fe0200000003392e00000004da240000000323fb00000004b75e000000030f820000000495af00000002f9f300000004751900000002e67000000004551700000002d4260000000435e600000002c13a00000004177800000002afaf00000003fa2b000000029e6000000003dda0000000028ccd00000003c1c8000000027d8100000003a68a000000026ce7000000038c39000000025e250000000372a10000000250160000000359c400000002416a0000000341630000000233c60000000329c10000000225dd0000000312e60000000217e600000002fcc6000000020a7200000002e72700000001fd0d00000002d20f00000001f03c00000002bdde00000001e34e00000002a9dd00000001d65f00000002963d00000001ca3b0000000282fb00000001bdd700000002705900000001b165000000025ead00000001a608000000024d25000000019a89000000023c59000000018f68000000022bdd0000000185f6000000021c0e000000017bd0000000020c9b00000001722a00000001fd5700000001690700000001ee52000000015ff500000001dfd600000001576e00000001d1f1000000014f0e00000001c4210000000146b400000001b6a2000000013e9c00000001a9a60000000136a1000000019d74000000012f4700000001919c00000001285100000001860f0000000121cf000000017ac8000000011aaa0000000170110000000113610000000165e5000000010d9e000000015b9200000001072a00000001516700000001008200000001478e00000000f9de000000013e2200000000f2f60000000134fe00000000ecd9000000012bb200000000e6d80000000122e500000000e0bb000000011a1c00000000daad0000000111c500000000d52b00000001097a00000000cffd00000001015900000000cace00000000f95b00000000c5a800000000f18700000000c06f00000000e9bb00000000bbb000000000e21200000000b79400000000da9f00000000b2f000000000d3a700000000ae7100000000cd6400000000a9cf00000000c75a00000000a57000000000c19c00000000a17a00000000bc1d000000009d9d00000000b79300000000997700000000b2880000000095b000000000ad9500000000921900000000a88f000000008e9800000000a406000000008af8000000009ff2000000008774000000009bb60000000083cf00000000977000000000808000000000939c000000007d2c000000008fe70000000079da000000008c2500000000767100000000885c00000000732e00000000848d000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify230 : check (it pt215 15) pt230 = true := by decide +kernel
theorem sound230 : Sound pt230 := transfer sound215 15 verify230

def pt245 : State := ⟨847, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0xce1ee0760000685ca8550000c66ce8f20000648aa89f0000bf052162000060dd96330000b7e4aa4700005d5063f30000b109b208000059e444650000aa701fef0000569b4c440000a416048100005373170900009df91eab000050675a82000098170f6c00004d75ef9c0000926d929000004aa3512c00008cfaac15000047ea6563000087bc1f5800004543b3a8000082b00789000042bb57c200007dd47ec30000404e6a6d00007927a60300003df7357c000074a7c02500003bb4dfc1000070531a8700003988841800006c2810630000377071b10000682512d90000356d58f3000064488f7a0000337b2b1c0000609132bb0000319db44c00005cfd709000002fd0a2d60000598c0f9300002e14f5580000563bb81300002c6936370000530b426400002acd07a200004ff940c00000294070a700004d049f9a000027c1977100004a2ddb660000264f265800004770ba7a000024ecc8a3000044cdcfe100002396e8d00000424420e30000224bb27400003fd2c7f60000210eff8500003d78b3c900001fdd4bc000003b351a5000001eb5dbcd00003907624700001d9a04ad000036ee372a00001c87d00a000034e91bf700001b80177b000032f7481800001a8189490000311803d20000198cbb9100002f4aad4e000018a0f77800002d8e8b37000017bb0c4100002be2ec86000016dfc89100002a4734100000160d82a2000028bacb0f000015426f360000273d1adf0000147e5826000025cd9b59000013c1b6c80000246bbdf30000130c0c830000231706d60000125c6edf000021cef6c2000011b437360000209314760000111177b100001f62f64800001073865700001e3e136800000fdd0d2500001d240c8600000f4b07bb00001c14787d00000ebea86800001b0f184600000e37e6c800001a13552f00000db4ed3b00001920ca5a00000d37e55800001837365e00000cbe278f00001756434500000c49f1680000167d9bd600000bd9c961000015acf2bd00000b6d1bde000014e3fcab00000b04f74d00001422edde00000aa03c27000013687dbb00000a3f48f9000012b4ec9d000009e1b5d700001207f7e000000987b3760000116174c000000930e0b8000010c1064a000008dcf264000010267db70000088b584200000f91a0910000083d8fb700000f023745000007f2932500000e78117c000007aa7ae400000df2ff2c000007644b5400000d72cedf00000721385100000cf7519d000006e03db600000c8060ac000006a1fbd900000c0dce4100000665ceac00000b9f6bb30000062be6e200000b351197000005f4133600000ace9c97000005be201d00000a6be6ad0000058a557700000a0ccce0000005584b9e000009b12b21000005281a8200000958e1d6000004f9a40200000903cfc1000004ccd83e000008b1db30000004a174b600000862e53300000477c02600000816cc160000044f9f7a000007cd827800000428f87800000786d90100000403808900000742c2fd000003df92b3000007012665000003bcef77000006c1ebe60000039b207100000684fbc80000037ab6670000064a445a0000035baf0b00000611ae930000033d3aab000005db42570000032078ef000005a6affa00000304b91d000005740524000002e9debd00000543321f000002cff3910000051420e3000002b7038d000004e6c2920000029efd80000004bb08e800000287b4c800000490e2ca0000027166280000046841070000025be4520000044114f60000024723ce0000041b50e30000023313e9000003f6e79c0000021fc3ca000003d3cc960000020d100f000003b1f386000001fb103a0000039151a0000001e99a3300000371d9ab000001d8de6800000353820f000001c8b365000003363ffd000001b9214b0000031a0b5e000001aa0d9b000002fed37a0000019b7999000002e4944d0000018d79b3000002cb44cf0000017ff8d5000002b2db2200000172fe950000029b4d1c000001666e630000028496d40000015a47a90000026eaf010000014e913c000002598c8b000001431fd0000002452828000001381aad000002317d6d0000012db11b0000021e84eb000001239d5b0000020c364800000119e832000001fa8ddc000001106c0e000001e98e7800000107381b000001d91d16000000fe455a000001c9417c000000f5bfc2000001b9f374000000ed9d98000001ab2efb000000e5c61d0000019ceecc000000de39350000018f2d7e000000d6d0f800000181e834000000cfaab4000001751925000000c888a600000168bc18000000c201300000015ccff0000000bba946000001514ba2000000b58e51000001462e95000000af9a030000013b73cd000000a9ceb1000001311984000000a410cb000001271a040000009e99820000011d7332000000997f95000001142162000000948f900000010b22100000008fcd450000010272850000008b0ab8000000fa0f7b000000867590000000f1f64c000000821008000000ea245e0000007db37a000000e296dd00000079b9e9000000db4c1a00000075e0f0000000d4412000000072183d000000cd744c0000006e6a06000000c6e2770000006aea48000000c08a760000006786d8000000ba69c80000006442f0000000b481bc00000060f4ae000000aec9a70000005de668000000a9434a0000005af39b000000a3ed840000005821040000009ec5760000005559ee00000099ca4000000052b2d000000094f9ee000000501a120000009052f60000004d9b220000008bd37f0000004b2d6a000000877b6100000048d1820000008347470000004688620000007f37220000004460900000007b49e0000000424ad0000000777da6000000403ce500000073d2300000003e3c860000007044fb0000003c53490000006cd6730000003a7c2100000069840e00000038b53f000000664e5500000036f64b0000006333340000003543b40000006031f700000033ae2b0000005d4a6a0000003220db0000005a7ab000000030979900000057c2e90000002f23840000005521110000002db9e70000005295780000002c5fb7000000501f860000002b02b70000004dbd5600000029c38b0000004b6ef900000028863b0000004934e600000027566d000000470bfa00000026310800000044f4db00000025150500000042ee9400000023ffaf00000040f96000000022f81b0000003f13d300000021f65b0000003d3e4100000020ff3f0000003b77370000002012b300000039bf120000001f24260000003814f40000001e414700000036781d0000001d699600000034e8540000001c9aa80000003364f50000001bc82000000031edce0000001b09b600000030827c0000001a4cce0000002f22270000001995910000002dccea00000018e55f0000002c82060000001831b30000002b41a9000000178bbb0000002a0af100000016e9be00000028dd86000000164fc400000027b95b00000015b2be000000269db4000000151db0000000258aab00000014942b000000247fbb000000140be9000000237cf90000001384a00000002281c7000000130490000000218e110000001283d000000020a2110000001207ab0000001fbcaf00000011939b0000001edd9f000000111b9b0000001e052200000010af140000001d32c9000000103f090000001c66350000000fd6fd0000001b9fd30000000f6fc60000001adede0000000f0bef0000001a239c0000000eaa92000000196dcc0000000e54e800000018bd070000000df89e0000001811800000000da13e000000176aa80000000d4d1800000016c8520000000cf7a3000000162a8a0000000ca7e20000001590ff0000000c5bb800000014fc000000000c0d1a000000146aad0000000bc4d200000013dd920000000b795f0000001354660000000b365700000012cec10000000aed9e000000124d050000000aa82e00000011cee20000000a656b0000001154120000000a216f00000010dc9c00000009e36400000010684f00000009a6090000000ff7600000000967550000000f8914000000092ec60000000f1d8d00000008f2b90000000eb51200000008b9970000000e4f2d0000000882340000000dec0b000000084cac0000000d8b82000000081a490000000d2d9200000007e6ea0000000cd23900000007b33e0000000c79220000000781d20000000c2253000000074d190000000bcdde000000071fa30000000b7bbf00000006efe20000000b2bb000000006c0b00000000addeb0000000697100000000a9251000000066cdc0000000a48b90000000640b00000000a00f600000006192f00000009bb0900000005edeb0000000976fa00000005c5bb0000000934b000000005a0e200000008f44c000000057b8000000008b56b0000000557f200000008782f0000000533f4000000083cc30000000510ab00000008029c00000004f1c500000007ca3c00000004d2a500000007938000000004b2fb000000075e1a000000049649000000072a3900000004787d00000006f7d9000000045dd000000006c6bb0000000442230000000696f50000000426f6000000066898000000040de0000000063b8700000003f416000000060fa800000003da8700000005e50200000003c2b300000005bba500000003a92900000005933f0000000392a8000000056bfa000000037b8c0000000545ba0000000363ff000000052099000000034e9700000004fc8900000003392e00000004d9150000000323fb00000004b69d000000030f8200000004952900000002f9f30000000474c300000002e6700000000454e200000002d4260000000435c600000002c13a00000004176700000002afaf00000003fa24000000029e6000000003dd9d000000028ccd00000003c1c8000000027d8100000003a68a000000026ce7000000038c39000000025e250000000372a10000000250160000000359c400000002416a0000000341630000000233c60000000329c10000000225dd0000000312e60000000217e600000002fcc6000000020a7200000002e72700000001fd0d00000002d20f00000001f03c00000002bdde00000001e34e00000002a9dd00000001d65f00000002963d00000001ca3b0000000282fb00000001bdd700000002705900000001b165000000025ead00000001a608000000024d25000000019a89000000023c59000000018f68000000022bdd0000000185f6000000021c0e000000017bd0000000020c9b00000001722a00000001fd5700000001690700000001ee52000000015ff500000001dfd600000001576e00000001d1f1000000014f0e00000001c4210000000146b400000001b6a2000000013e9c00000001a9a60000000136a1000000019d74000000012f4700000001919c00000001285100000001860f0000000121cf000000017ac8000000011aaa0000000170110000000113610000000165e5000000010d9e000000015b9200000001072a00000001516700000001008200000001478e00000000f9de000000013e2200000000f2f60000000134fe00000000ecd9000000012bb200000000e6d80000000122e500000000e0bb000000011a1c00000000daad0000000111c500000000d52b00000001097a00000000cffd00000001015900000000cace00000000f95b00000000c5a800000000f18700000000c06f00000000e9bb00000000bbb000000000e21200000000b79400000000da9f00000000b2f000000000d3a700000000ae7100000000cd6400000000a9cf00000000c75a00000000a57000000000c19c00000000a17a00000000bc1d000000009d9d00000000b79300000000997700000000b2880000000095b000000000ad9500000000921900000000a88f000000008e9800000000a406000000008af8000000009ff2000000008774000000009bb60000000083cf00000000977000000000808000000000939c000000007d2c000000008fe70000000079da000000008c2500000000767100000000885c00000000732e00000000848d000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify245 : check (it pt230 15) pt245 = true := by decide +kernel
theorem sound245 : Sound pt245 := transfer sound230 15 verify245

def pt260 : State := ⟨1771, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x650cb7850000298d64c800006165ac80000028196b8500005de10ace000026b11f8d00005a7dc1d6000025545fd10000573ab6a30000240418ee000054164a5a000022c250da0000510f55e60000218d6ded00004e2516840000205fc5ac00004b5626fa00001f3cdfa0000048a19bb700001e26536200004606a1b700001d19badd00004383ffe700001c14686e00004119169c00001b15e97000003ec4da6500001a25930400003c866f930000193d4cc500003a5d27a50000185d5bdc00003848176c000017816c5e000036467f65000016b0cf1100003457b74e000015e81b6f0000327af8c3000015263905000030afb58100001469e2ca00002ef535d6000013b4b79d00002d4adfae00001307849200002bb01c000000125f6ec100002a245c95000011bb1058000028a6df240000111f30d80000273756f600001089160d000025d5dc1300000ff6d121000024807cd100000f6991c80000233784f300000ee28173000021fa7c9800000e5f183c000020c8fc8b00000de1673200001fa2924000000d6793ab00001e86c5e200000cf1cbe900001d755c1c00000c806f4000001c6da66f00000c1306f300001b6f779f00000ba9439400001a7a79b000000b4331e20000198e494600000ae0b2cb000018aaaa0500000a81acbd000017cf34a400000a25740d000016fbb3c1000009cce8f20000162fb09c00000977aa4f0000156af18200000925a4ea000014ad3ff8000008d5f450000013f65c8f0000088910d800001346022a0000083f4f5b0000129bf6cf000007f768d2000011f80584000007b2ff3700001159fecb0000077092a4000010c178810000072f90350000102e5c64000006f226cb00000fa07db8000006b5f8e200000f17abb50000067bfc6900000e93ca4500000644bae600000e14945d0000060eac1b00000d99f288000005da955500000d23a79b000005a8b39100000cb16b7f00000577b50b00000c433a6f000005496b4e00000bd8efc90000051c1c4600000b72680d000004f0c3ee00000b0fc158000004c6aa4e00000ab060930000049e29ab00000a545fe100000476dac0000009fba3a000000450d7ab000009a5ff030000042c8f2c00000953504400000408efcb0000090388ab000003e66e4a000008b69171000003c5c6440000086c4cfe000003a5cf65000008249ef40000038751aa000007df71570000036999a50000079cad6c0000034d42af0000075c3eaa000003313dab0000071e14e500000317205a000006e210e1000002fd13b1000006a82147000002e4886700000670358a000002ccb4070000063a375f000002b58bd00000060619ef0000029f4a00000005d3cb85000002898bb6000005a33bb700000274e51900000574595500000260e73b0000054712530000024d6e6d0000051b5c510000023aac7b000004f12cc20000022891db000004c86b65000002173ce2000004a111a40000020657b30000047b0d63000001f621e50000045655f0000001e6269200000432e31d000001d6d40b000004109f67000001c821d0000003ef871a000001b9e27c000003cf8dd0000001ac12b4000003b0a9bc0000019e5bc100000392e326000001917bfe00000376062a00000185350f0000035a267d0000017932b70000033f371a0000016d8176000003252aed00000161f9c80000030c019600000157405b000002f3ab170000014ce6ae000002dc275100000142ce8f000002c569b200000138d6c3000002af6c850000012f23a30000029a2d2d00000126279300000285a19a0000011d638e00000271bf0300000114d44d0000025e87e10000010bee110000024bf36c0000010405ba00000239f8e0000000fc724d000002289804000000f5110500000217c74d000000ed7c0300000207885b000000e62841000001f7cd30000000df9071000001e8963e000000d9376f000001d9de08000000d2c974000001cba0af000000cc6858000001bdda50000000c638cc000001b08521000000c0acfc000001a39f14000000bb14610000019724dd000000b59abf0000018b0cf8000000b056090000017f5bed000000ab001d000001740a06000000a6219000000169136f000000a189c30000015e79980000009cfa5e000001543a190000009873530000014a495f00000093eda000000140a9b00000008fab630000013758460000008baf1d0000012e514b00000087d4850000012593bd00000084139f0000011d1b8d00000080595e00000114e9080000007c93980000010cf77c000000790b0300000105456500000075da8b000000fdd310000000729d12000000f699b80000006f9bea000000ef9a490000006c9b4f000000e8d2eb00000069b187000000e2405200000066c56a000000dbe33500000063fe91000000d5b6b4000000616538000000cfbc460000005ed8d1000000c9ef850000005c6865000000c4529800000059eed7000000bedfcd000000579034000000b9985f000000553fb2000000b47923000000530344000000af813500000050e12d000000aab0810000004ece2a000000a604f60000004cd7e1000000a17edd0000004adb490000009d19af00000048ecab00000098d7c50000004719cf00000094b5de000000455be700000090b46600000043942d0000008cce3600000041e4750000008905c7000000403c650000008559560000003eaa8200000081c78a0000003d25b30000007e50370000003ba4fb0000007af1770000003a240300000077abe300000038c4fe000000747e1300000037592400000071681900000035fc970000006e672700000034a20b0000006b7c870000003366d300000068a719000000322ee400000065e64300000030fd050000006339260000002fd179000000609ebc0000002ebf360000005e17840000002db1f70000005ba1950000002ca1d1000000593cd60000002b9cf200000056e99b0000002a9ba700000054a6d600000029ba9100000052735500000028c3bc000000504f3d00000027dd480000004e3a6100000026e9c60000004c33710000002612dd0000004a3b330000002530020000004850b50000002459d20000004672950000002391be00000044a1a100000022c3d900000042ddac00000022001b00000041251f0000002132ae0000003f7896000000207b2a0000003dd6f60000001fb2870000003c41380000001efa400000003ab6370000001e48ee0000003935200000001d923800000037bde10000001cf0880000003650130000001c3fed00000034eb130000001ba0ce000000338fa40000001afceb000000323d1a0000001a6dab00000030f2aa00000019d4720000002fb0e1000000193a040000002e765f00000018a4dc0000002d43c90000001810df0000002c19860000001789890000002af64800000016ede100000029db1c000000166fad00000028c6e000000015e93600000027b863000000156b2f00000026b0dc00000014f1aa00000025af97000000146ce900000024b4f500000013fe6900000023c0de0000001382a100000022d2870000001310c200000021ea45000000129e6f000000210841000000122b26000000202bb000000011c0b10000001f547b0000001152f40000001e829f00000010e8dd0000001db53a00000010822d0000001ced13000000101bb00000001c29da0000000fbecd0000001b6b7d0000000f58330000001ab2010000000efd1200000019fda60000000e9c15000000194d9f0000000e4ef300000018a2220000000df57c00000017fb5c0000000d9e300000001758600000000d4d1800000016b9720000000cf7a3000000161e930000000ca7e20000001587680000000c5bb800000014f4790000000c0d1a0000001464dc0000000bc4d200000013d9280000000b795f00000013512a0000000b365700000012cc6e0000000aed9e000000124b690000000aa82e00000011cddd0000000a656b00000011537f0000000a216f00000010dc4b00000009e36400000010682c00000009a6090000000ff7580000000967550000000f8913000000092ec60000000f1d8d00000008f2b90000000eb51200000008b9970000000e4f2d0000000882340000000dec0b000000084cac0000000d8b82000000081a490000000d2d9200000007e6ea0000000cd23900000007b33e0000000c79220000000781d20000000c2253000000074d190000000bcdde000000071fa30000000b7bbf00000006efe20000000b2bb000000006c0b00000000addeb0000000697100000000a9251000000066cdc0000000a48b90000000640b00000000a00f600000006192f00000009bb0900000005edeb0000000976fa00000005c5bb0000000934b000000005a0e200000008f44c000000057b8000000008b56b0000000557f200000008782f0000000533f4000000083cc30000000510ab00000008029c00000004f1c500000007ca3c00000004d2a500000007938000000004b2fb000000075e1a000000049649000000072a3900000004787d00000006f7d9000000045dd000000006c6bb0000000442230000000696f50000000426f6000000066898000000040de0000000063b8700000003f416000000060fa800000003da8700000005e50200000003c2b300000005bba500000003a92900000005933f0000000392a8000000056bfa000000037b8c0000000545ba0000000363ff000000052099000000034e9700000004fc8900000003392e00000004d9150000000323fb00000004b69d000000030f8200000004952900000002f9f30000000474c300000002e6700000000454e200000002d4260000000435c600000002c13a00000004176700000002afaf00000003fa24000000029e6000000003dd9d000000028ccd00000003c1c8000000027d8100000003a68a000000026ce7000000038c39000000025e250000000372a10000000250160000000359c400000002416a0000000341630000000233c60000000329c10000000225dd0000000312e60000000217e600000002fcc6000000020a7200000002e72700000001fd0d00000002d20f00000001f03c00000002bdde00000001e34e00000002a9dd00000001d65f00000002963d00000001ca3b0000000282fb00000001bdd700000002705900000001b165000000025ead00000001a608000000024d25000000019a89000000023c59000000018f68000000022bdd0000000185f6000000021c0e000000017bd0000000020c9b00000001722a00000001fd5700000001690700000001ee52000000015ff500000001dfd600000001576e00000001d1f1000000014f0e00000001c4210000000146b400000001b6a2000000013e9c00000001a9a60000000136a1000000019d74000000012f4700000001919c00000001285100000001860f0000000121cf000000017ac8000000011aaa0000000170110000000113610000000165e5000000010d9e000000015b9200000001072a00000001516700000001008200000001478e00000000f9de000000013e2200000000f2f60000000134fe00000000ecd9000000012bb200000000e6d80000000122e500000000e0bb000000011a1c00000000daad0000000111c500000000d52b00000001097a00000000cffd00000001015900000000cace00000000f95b00000000c5a800000000f18700000000c06f00000000e9bb00000000bbb000000000e21200000000b79400000000da9f00000000b2f000000000d3a700000000ae7100000000cd6400000000a9cf00000000c75a00000000a57000000000c19c00000000a17a00000000bc1d000000009d9d00000000b79300000000997700000000b2880000000095b000000000ad9500000000921900000000a88f000000008e9800000000a406000000008af8000000009ff2000000008774000000009bb60000000083cf00000000977000000000808000000000939c000000007d2c000000008fe70000000079da000000008c2500000000767100000000885c00000000732e00000000848d000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify260 : check (it pt245 15) pt260 = true := by decide +kernel
theorem sound260 : Sound pt260 := transfer sound245 15 verify260

def pt275 : State := ⟨3692, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x30c61dc000000f5d2dfd00002f27878e00000ee1f67c00002d97895c00000e68307000002c15907100000df4329d00002aa1063300000d83b19f00002939551900000d176cc2000027de2a7a00000caf11810000268f275500000c48f9940000254ba48600000be6d834000024138e7300000b87eca0000022e61ab700000b2db5cd000021c2f6b100000ad3043f000020a9fe6600000a7bac3e00001f9ac6b100000a29f97b00001e94ed9a000009d8990500001d97fe870000098c861300001ca39dea0000093e37e500001bb797d0000008f725a100001ad3c3cb000008b01c20000019f7b6200000086c6b330000192349930000082aa0b800001855c688000007e845ad0000178f3fa3000007acfcc2000016cf86e300000771677200001616537e00000735ccb500001563a4f1000006feffaa000014b68c9d000006c960750000140f9d8000000693b2c30000136df67a0000066148bb000012d1c9440000063038ee0000123b5aa8000006007e6c000011a953df000005d35f920000111c3616000005a71ebb00001093ce020000057b191200001010167f00000551b5a100000f90cd8500000529b4b000000f15e411000005027db000000e9eae62000004db836300000e2b6ddf000004b7f6d000000dbc180b000004945d2100000d5077df00000471b18900000ce876430000045002af00000c83f6f9000004301a3800000c22879800000411264500000bc44c60000003f2dbfb00000b69358e000003d4f10600000b111075000003b98b5500000abbe32b0000039df59200000a69857500000382d7ad00000a19e13600000369d249000009cca63600000350894c00000981f63d00000339584e00000939b5f70000032174ec000008f3c93d0000030bcea8000008b01f13000002f5ecfb0000086eb284000002dff7890000082f5425000002cbff4d000007f1fda7000002b90e83000007b68c02000002a57e350000077d0e44000002926a18000007455feb0000028129170000070f751c000002708958000006db67f40000025e270d000006a8e4d00000024ea81c00000677fa040000023f795e000006489a2c0000022e83ac0000061abe3a00000220b9e1000005ee434a00000212ed47000005c330ee00000204867f000005997fa6000001f632e1000005711671000001e9ec6c00000549f233000001dd4e99000005240a7f000001cfbaa4000004ff5407000001c47f55000004dbb345000001b8ec1a000004b936f3000001adacd800000497bdd3000001a1f4aa000004774df800000197f72400000457e3b50000018db66700000439607c0000018360600000041bd8c200000179655b000003ff232f000001703e86000003e3504100000166e9b5000003c85d490000015dbe2a000003ae23a40000015538b600000394be9e0000014d422f0000037c160a000001454cb20000036427990000013d1fd30000034ceb820000013560810000033661020000012e35d3000003207de000000126d3460000030b36080000011fbb86000002f695e100000118e336000002e2826e000001122c10000002cf0b680000010bb5f0000002bc204000000104fe65000002a9cc80000000ff17c600000297eccd000000f969cd0000028696cc000000f3bfe400000275c018000000edf174000002655c42000000e87e280000025574d5000000e365d400000245f946000000de725c00000236f373000000d93d590000022856d2000000d464df0000021a2177000000cf6b800000020c553d000000cb2635000001feec60000000c66017000001f1dead000000c270ec000001e53084000000bdffac000001d8da72000000b9d8b6000001ccddb1000000b5ce2f000001c13383000000b20fa6000001b5d864000000ae3a28000001aacee0000000aa223a000001a00f02000000a6b6e0000001959561000000a328cc0000018b6803000000a00990000001817a400000009c4d8e00000177d29000000099531b0000016e6e2f00000095f63100000165476100000092ec930000015c626a0000008fc6dc00000153b74f0000008ce49c0000014b474a0000008985f60000014310ac00000086bf3c0000013b0e39000000840c3a0000013340d200000081328a0000012ba8fc0000007e8862000001243afe0000007bc38b0000011d006c00000079320500000115f4d2000000769fdb0000010f15db000000745a6a00000108659900000071e14100000101dc710000006f99cd000000fb800a0000006d263e000000f54b550000006ae653000000ef39a1000000688676000000e952480000006661c0000000e38ca9000000642e1a000000ddecc7000000622b32000000d872c70000006003e2000000d316610000005e03f2000000cddf5d0000005bbc17000000c8c6af00000059eb02000000c3cebf00000057fb9a000000bef55d000000561e31000000ba3665000000542ca6000000b595340000005267b0000000b11318000000509792000000acab3b0000004ed028000000a860cc0000004d1891000000a430fe0000004b52ae000000a01bf800000049c6be0000009c232a000000480620000000983d6a0000004681470000009472ac00000044e2e600000090bd6f0000004374fe0000008d1faa00000041e47b00000089964f0000004071b300000086202e0000003ef77e00000082c0610000003d8e100000007f75920000003c405b0000007c3d3b0000003ad55d0000007919f30000003987ee000000760a8c00000038399b000000730c5000000036e8f700000070230f00000035ab590000006d49d50000003452d70000006a833f0000003339f400000067cfbd000000320316000000652afb00000030e65f0000006297d40000002fbb5e0000006015330000002eba9b0000005da2190000002db1f70000005b3e950000002ca1d100000058ea120000002b9cf200000056a4aa0000002a9ba7000000546e7e00000029ba9100000052452800000028c3bc0000005029f700000027dd480000004e1d2600000026e9c60000004c1c510000002612dd0000004a297600000025300200000048438a0000002459d20000004668b90000002391be000000449a9500000022c3d900000042d8ce00000022001b0000004121e00000002132ae0000003f76a7000000207b2a0000003dd5d10000001fb2870000003c40ab0000001efa400000003ab61b0000001e48ee0000003935160000001d923800000037bde10000001cf0880000003650130000001c3fed00000034eb130000001ba0ce000000338fa40000001afceb000000323d1a0000001a6dab00000030f2aa00000019d4720000002fb0e1000000193a040000002e765f00000018a4dc0000002d43c90000001810df0000002c19860000001789890000002af64800000016ede100000029db1c000000166fad00000028c6e000000015e93600000027b863000000156b2f00000026b0dc00000014f1aa00000025af97000000146ce900000024b4f500000013fe6900000023c0de0000001382a100000022d2870000001310c200000021ea45000000129e6f000000210841000000122b26000000202bb000000011c0b10000001f547b0000001152f40000001e829f00000010e8dd0000001db53a00000010822d0000001ced13000000101bb00000001c29da0000000fbecd0000001b6b7d0000000f58330000001ab2010000000efd1200000019fda60000000e9c15000000194d9f0000000e4ef300000018a2220000000df57c00000017fb5c0000000d9e300000001758600000000d4d1800000016b9720000000cf7a3000000161e930000000ca7e20000001587680000000c5bb800000014f4790000000c0d1a0000001464dc0000000bc4d200000013d9280000000b795f00000013512a0000000b365700000012cc6e0000000aed9e000000124b690000000aa82e00000011cddd0000000a656b00000011537f0000000a216f00000010dc4b00000009e36400000010682c00000009a6090000000ff7580000000967550000000f8913000000092ec60000000f1d8d00000008f2b90000000eb51200000008b9970000000e4f2d0000000882340000000dec0b000000084cac0000000d8b82000000081a490000000d2d9200000007e6ea0000000cd23900000007b33e0000000c79220000000781d20000000c2253000000074d190000000bcdde000000071fa30000000b7bbf00000006efe20000000b2bb000000006c0b00000000addeb0000000697100000000a9251000000066cdc0000000a48b90000000640b00000000a00f600000006192f00000009bb0900000005edeb0000000976fa00000005c5bb0000000934b000000005a0e200000008f44c000000057b8000000008b56b0000000557f200000008782f0000000533f4000000083cc30000000510ab00000008029c00000004f1c500000007ca3c00000004d2a500000007938000000004b2fb000000075e1a000000049649000000072a3900000004787d00000006f7d9000000045dd000000006c6bb0000000442230000000696f50000000426f6000000066898000000040de0000000063b8700000003f416000000060fa800000003da8700000005e50200000003c2b300000005bba500000003a92900000005933f0000000392a8000000056bfa000000037b8c0000000545ba0000000363ff000000052099000000034e9700000004fc8900000003392e00000004d9150000000323fb00000004b69d000000030f8200000004952900000002f9f30000000474c300000002e6700000000454e200000002d4260000000435c600000002c13a00000004176700000002afaf00000003fa24000000029e6000000003dd9d000000028ccd00000003c1c8000000027d8100000003a68a000000026ce7000000038c39000000025e250000000372a10000000250160000000359c400000002416a0000000341630000000233c60000000329c10000000225dd0000000312e60000000217e600000002fcc6000000020a7200000002e72700000001fd0d00000002d20f00000001f03c00000002bdde00000001e34e00000002a9dd00000001d65f00000002963d00000001ca3b0000000282fb00000001bdd700000002705900000001b165000000025ead00000001a608000000024d25000000019a89000000023c59000000018f68000000022bdd0000000185f6000000021c0e000000017bd0000000020c9b00000001722a00000001fd5700000001690700000001ee52000000015ff500000001dfd600000001576e00000001d1f1000000014f0e00000001c4210000000146b400000001b6a2000000013e9c00000001a9a60000000136a1000000019d74000000012f4700000001919c00000001285100000001860f0000000121cf000000017ac8000000011aaa0000000170110000000113610000000165e5000000010d9e000000015b9200000001072a00000001516700000001008200000001478e00000000f9de000000013e2200000000f2f60000000134fe00000000ecd9000000012bb200000000e6d80000000122e500000000e0bb000000011a1c00000000daad0000000111c500000000d52b00000001097a00000000cffd00000001015900000000cace00000000f95b00000000c5a800000000f18700000000c06f00000000e9bb00000000bbb000000000e21200000000b79400000000da9f00000000b2f000000000d3a700000000ae7100000000cd6400000000a9cf00000000c75a00000000a57000000000c19c00000000a17a00000000bc1d000000009d9d00000000b79300000000997700000000b2880000000095b000000000ad9500000000921900000000a88f000000008e9800000000a406000000008af8000000009ff2000000008774000000009bb60000000083cf00000000977000000000808000000000939c000000007d2c000000008fe70000000079da000000008c2500000000767100000000885c00000000732e00000000848d000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify275 : check (it pt260 15) pt275 = true := by decide +kernel
theorem sound275 : Sound pt275 := transfer sound260 15 verify275

def pt290 : State := ⟨7682, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x1a633d0200000691c34f000019ab67660000066a68d0000018f91aa400000641be840000184ba8a60000061c951a000017a3add1000005f8c3da00001700adf2000005d2a2b2000016630ac3000005b2f481000015c94d360000058c5dfc00001534409e0000056e6e71000014a3b3cc0000054ecedb000014183483000005301cb60000138fb304000005122dec0000130b6e1d000004f0b7030000128b3c01000004d750760000120ed735000004bb4bc8000011962c7a0000049edb64000011209fbd000004869b13000010aeb3ed00000469a9cb00001040270500000452930000000fd4af130000043b5e2900000f6c71fc0000042052c600000f06ff330000040a0ff000000ea48545000003f4a69000000e44df2f000003deb48400000de80f20000003c93bf800000d8df9d3000003b43d6500000d360a23000003a132e500000ce102b40000038ea20f00000c8e317f0000037882e700000c3db7b3000003692cad00000befb80600000356855900000ba3999600000343a6d200000b59b49200000334d85600000b11bf81000003242f1500000acbf72500000312967a00000a882e3f00000305a24d00000a4635ed000002f5278000000a05dc5b000002e6a3be000009c768ba000002d91b530000098aadc7000002cb72e00000094f795f000002bcb0f70000091602a2000002b16236000008de3a30000002a51401000008a7aaaf00000297a382000008728d600000028c7f310000083ef806000002804c620000080c9d3a000002745345000007dbab4d00000269698b000007ac1ed00000025eba0b0000077dc76600000252fb4300000750ad3a000002490b0600000724abcf0000023f93fc000006f9d70f00000235801b000006d0222b0000022b44cb000006a788ca0000022308970000067ffee200000217cc340000065966660000020f562800000633ed0900000205a7b10000060f2d5a000001fc0772000005eb8349000001f37d71000005c8bd24000001e9b1ae000005a6cc4e000001e23f5300000585dfae000001d8043b00000565adec000001d1adb000000546465f000001c87c6000000527b09b000001bf974100000509da3a000001b7b439000004ecb03a000001af7d85000004d03ecc000001a77f57000004b477fb0000019e9058000004995296000001983e240000047ed89a000001901e4900000464f6360000018872fe0000044bbb8800000180d3f800000432ff1e00000179ee560000041ae44300000172a6260000040346dd0000016c5f5d000003ec258a00000165694f000003d5a5b60000015ecd5a000003bf899300000158293b000003aa019d000001516e4700000394dd010000014b7c9200000380338a00000144b7680000036c00ab0000013e921100000358289500000138489100000344c9e000000133083500000331c5a50000012cc26c0000031f337e000001270aaf0000030ceeff00000120cf68000002fb1d0c0000011b7de4000002e99e5d000001157c54000002d879e0000001108c79000002c7b64c0000010a68fa000002b7417000000105d7fa000002a7325e000001005ee5000002976ad4000000fb8ab10000028813f6000000f63c3a00000278fa27000000f213d70000026a3853000000ed31060000025bcbf2000000e81bd10000024d9f5c000000e34bb10000023fd116000000df384b00000232434e000000daa0d4000002250d6e000000d61650000002181a14000000d1930c0000020b737e000000cd8def000001ff1c15000000c95279000001f30128000000c530a5000001e73134000000c1477f000001dba13b000000bd5688000001d054ed000000b93344000001c54bae000000b570b6000001ba781c000000b1b419000001afe995000000ae1ea5000001a58fa1000000aa075d0000019b72d6000000a6b6e0000001918dc9000000a328cc00000187e277000000a009900000017e706a0000009c4d8e00000175314100000099531b0000016c2d2600000095f631000001635f3300000092ec930000015ac5a40000008fc6dc0000015261830000008ce49c0000014a2c5f0000008985f600000142297e00000086bf3c0000013a54a6000000840c3a00000132aaf500000081328a0000012b333d0000007e886200000123de730000007bc38b0000011cb99300000079320500000115c13e000000769fdb0000010ef00c000000745a6a000001084bae00000071e14100000101cb3a0000006f99cd000000fb75500000006d263e000000f545ae0000006ae653000000ef367c000000688676000000e9510c0000006661c0000000e38c55000000642e1a000000ddecc7000000622b32000000d872c70000006003e2000000d316610000005e03f2000000cddf5d0000005bbc17000000c8c6af00000059eb02000000c3cebf00000057fb9a000000bef55d000000561e31000000ba3665000000542ca6000000b595340000005267b0000000b11318000000509792000000acab3b0000004ed028000000a860cc0000004d1891000000a430fe0000004b52ae000000a01bf800000049c6be0000009c232a000000480620000000983d6a0000004681470000009472ac00000044e2e600000090bd6f0000004374fe0000008d1faa00000041e47b00000089964f0000004071b300000086202e0000003ef77e00000082c0610000003d8e100000007f75920000003c405b0000007c3d3b0000003ad55d0000007919f30000003987ee000000760a8c00000038399b000000730c5000000036e8f700000070230f00000035ab590000006d49d50000003452d70000006a833f0000003339f400000067cfbd000000320316000000652afb00000030e65f0000006297d40000002fbb5e0000006015330000002eba9b0000005da2190000002db1f70000005b3e950000002ca1d100000058ea120000002b9cf200000056a4aa0000002a9ba7000000546e7e00000029ba9100000052452800000028c3bc0000005029f700000027dd480000004e1d2600000026e9c60000004c1c510000002612dd0000004a297600000025300200000048438a0000002459d20000004668b90000002391be000000449a9500000022c3d900000042d8ce00000022001b0000004121e00000002132ae0000003f76a7000000207b2a0000003dd5d10000001fb2870000003c40ab0000001efa400000003ab61b0000001e48ee0000003935160000001d923800000037bde10000001cf0880000003650130000001c3fed00000034eb130000001ba0ce000000338fa40000001afceb000000323d1a0000001a6dab00000030f2aa00000019d4720000002fb0e1000000193a040000002e765f00000018a4dc0000002d43c90000001810df0000002c19860000001789890000002af64800000016ede100000029db1c000000166fad00000028c6e000000015e93600000027b863000000156b2f00000026b0dc00000014f1aa00000025af97000000146ce900000024b4f500000013fe6900000023c0de0000001382a100000022d2870000001310c200000021ea45000000129e6f000000210841000000122b26000000202bb000000011c0b10000001f547b0000001152f40000001e829f00000010e8dd0000001db53a00000010822d0000001ced13000000101bb00000001c29da0000000fbecd0000001b6b7d0000000f58330000001ab2010000000efd1200000019fda60000000e9c15000000194d9f0000000e4ef300000018a2220000000df57c00000017fb5c0000000d9e300000001758600000000d4d1800000016b9720000000cf7a3000000161e930000000ca7e20000001587680000000c5bb800000014f4790000000c0d1a0000001464dc0000000bc4d200000013d9280000000b795f00000013512a0000000b365700000012cc6e0000000aed9e000000124b690000000aa82e00000011cddd0000000a656b00000011537f0000000a216f00000010dc4b00000009e36400000010682c00000009a6090000000ff7580000000967550000000f8913000000092ec60000000f1d8d00000008f2b90000000eb51200000008b9970000000e4f2d0000000882340000000dec0b000000084cac0000000d8b82000000081a490000000d2d9200000007e6ea0000000cd23900000007b33e0000000c79220000000781d20000000c2253000000074d190000000bcdde000000071fa30000000b7bbf00000006efe20000000b2bb000000006c0b00000000addeb0000000697100000000a9251000000066cdc0000000a48b90000000640b00000000a00f600000006192f00000009bb0900000005edeb0000000976fa00000005c5bb0000000934b000000005a0e200000008f44c000000057b8000000008b56b0000000557f200000008782f0000000533f4000000083cc30000000510ab00000008029c00000004f1c500000007ca3c00000004d2a500000007938000000004b2fb000000075e1a000000049649000000072a3900000004787d00000006f7d9000000045dd000000006c6bb0000000442230000000696f50000000426f6000000066898000000040de0000000063b8700000003f416000000060fa800000003da8700000005e50200000003c2b300000005bba500000003a92900000005933f0000000392a8000000056bfa000000037b8c0000000545ba0000000363ff000000052099000000034e9700000004fc8900000003392e00000004d9150000000323fb00000004b69d000000030f8200000004952900000002f9f30000000474c300000002e6700000000454e200000002d4260000000435c600000002c13a00000004176700000002afaf00000003fa24000000029e6000000003dd9d000000028ccd00000003c1c8000000027d8100000003a68a000000026ce7000000038c39000000025e250000000372a10000000250160000000359c400000002416a0000000341630000000233c60000000329c10000000225dd0000000312e60000000217e600000002fcc6000000020a7200000002e72700000001fd0d00000002d20f00000001f03c00000002bdde00000001e34e00000002a9dd00000001d65f00000002963d00000001ca3b0000000282fb00000001bdd700000002705900000001b165000000025ead00000001a608000000024d25000000019a89000000023c59000000018f68000000022bdd0000000185f6000000021c0e000000017bd0000000020c9b00000001722a00000001fd5700000001690700000001ee52000000015ff500000001dfd600000001576e00000001d1f1000000014f0e00000001c4210000000146b400000001b6a2000000013e9c00000001a9a60000000136a1000000019d74000000012f4700000001919c00000001285100000001860f0000000121cf000000017ac8000000011aaa0000000170110000000113610000000165e5000000010d9e000000015b9200000001072a00000001516700000001008200000001478e00000000f9de000000013e2200000000f2f60000000134fe00000000ecd9000000012bb200000000e6d80000000122e500000000e0bb000000011a1c00000000daad0000000111c500000000d52b00000001097a00000000cffd00000001015900000000cace00000000f95b00000000c5a800000000f18700000000c06f00000000e9bb00000000bbb000000000e21200000000b79400000000da9f00000000b2f000000000d3a700000000ae7100000000cd6400000000a9cf00000000c75a00000000a57000000000c19c00000000a17a00000000bc1d000000009d9d00000000b79300000000997700000000b2880000000095b000000000ad9500000000921900000000a88f000000008e9800000000a406000000008af8000000009ff2000000008774000000009bb60000000083cf00000000977000000000808000000000939c000000007d2c000000008fe70000000079da000000008c2500000000767100000000885c00000000732e00000000848d000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify290 : check (it pt275 15) pt290 = true := by decide +kernel
theorem sound290 : Sound pt290 := transfer sound275 15 verify290

def pt305 : State := ⟨15983, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x13b0ff210000052727ed0000134ad5230000051546b2000012e6f7c4000004fef96b000012847b48000004ecd0990000122495a6000004da1d18000011c6ee23000004c5fcaf0000116b78f5000004b3674a0000111173c90000049eb3a8000010b981120000048eb76000001063326900000479c4920000100f3cc60000046a413b00000fbc8e220000045583be00000f6bbf6000000443f2f000000f1c57bc00000433109a00000ecef97e00000421c8dc00000e8318a900000411a31900000e3889d3000003fff6e200000def98c1000003f0dfc600000da822e0000003e16f6b00000d61faa7000003d2287800000d1d7fce000003c0d0fe00000cda1aba000003afebf800000c983694000003a2c4d600000c5792a300000393c9a900000c184db800000384f93800000bda27a70000037686ed00000b9d24eb00000367cb0a00000b617c2a0000035abdd500000b2700480000034ac99f00000aed741a0000033dd87200000ab5525700000332dded00000a7de0010000032257ab00000a4790c900000317aa9b00000a11f74e0000030a9cad000009dd9c5c000002fc7932000009aa1741000002f2add5000009779bd5000002e3e0e700000945b27e000002d8f5f000000914fa48000002cd0fdc000008e50a86000002c10965000008b5f427000002b53e3c00000887bf91000002aa0e400000085a9bc7000002a093650000082de9800000029339c7000008024d730000028928d4000007d76a1a0000027e3b7d000007ad7921000002724c440000078442930000026897270000075c20400000025deb4b00000734817f00000252fb430000070ddbcc000002490b06000006e7afc30000023f93fc000006c2671e00000235801b0000069dadb10000022b44cb00000679d5570000022308970000065692b500000217cc340000063415cf0000020f562800000612476900000205a7b1000005f10d42000001fc0772000005d09859000001f37d71000005b0cb3f000001e9b1ae00000591a955000001e23f53000005733037000001d8043b000005555d99000001d1adb000000537f7a9000001c87c600000051b5a24000001bf9741000004ff1f77000001b7b439000004e392c3000001af7d85000004c867b6000001a77f57000004ade2980000019e905800000493c252000001983e240000047a37a0000001901e49000004612bb40000018872fe00000448a43a00000180d3f8000004308a0700000179ee5600000418ed1700000172a62600000401c5080000016c5f5d000003eaf9e100000165694f000003d4cd4e0000015ecd5a000003bee97100000158293b000003a994fe000001516e4700000394947d0000014b7c9200000380072d00000144b7680000036be7ec0000013e9211000003581c7500000138489100000344c67f00000133083500000331c49d0000012cc26c0000031f3379000001270aaf0000030ceeff00000120cf68000002fb1d0c0000011b7de4000002e99e5d000001157c54000002d879e0000001108c79000002c7b64c0000010a68fa000002b7417000000105d7fa000002a7325e000001005ee5000002976ad4000000fb8ab10000028813f6000000f63c3a00000278fa27000000f213d70000026a3853000000ed31060000025bcbf2000000e81bd10000024d9f5c000000e34bb10000023fd116000000df384b00000232434e000000daa0d4000002250d6e000000d61650000002181a14000000d1930c0000020b737e000000cd8def000001ff1c15000000c95279000001f30128000000c530a5000001e73134000000c1477f000001dba13b000000bd5688000001d054ed000000b93344000001c54bae000000b570b6000001ba781c000000b1b419000001afe995000000ae1ea5000001a58fa1000000aa075d0000019b72d6000000a6b6e0000001918dc9000000a328cc00000187e277000000a009900000017e706a0000009c4d8e00000175314100000099531b0000016c2d2600000095f631000001635f3300000092ec930000015ac5a40000008fc6dc0000015261830000008ce49c0000014a2c5f0000008985f600000142297e00000086bf3c0000013a54a6000000840c3a00000132aaf500000081328a0000012b333d0000007e886200000123de730000007bc38b0000011cb99300000079320500000115c13e000000769fdb0000010ef00c000000745a6a000001084bae00000071e14100000101cb3a0000006f99cd000000fb75500000006d263e000000f545ae0000006ae653000000ef367c000000688676000000e9510c0000006661c0000000e38c55000000642e1a000000ddecc7000000622b32000000d872c70000006003e2000000d316610000005e03f2000000cddf5d0000005bbc17000000c8c6af00000059eb02000000c3cebf00000057fb9a000000bef55d000000561e31000000ba3665000000542ca6000000b595340000005267b0000000b11318000000509792000000acab3b0000004ed028000000a860cc0000004d1891000000a430fe0000004b52ae000000a01bf800000049c6be0000009c232a000000480620000000983d6a0000004681470000009472ac00000044e2e600000090bd6f0000004374fe0000008d1faa00000041e47b00000089964f0000004071b300000086202e0000003ef77e00000082c0610000003d8e100000007f75920000003c405b0000007c3d3b0000003ad55d0000007919f30000003987ee000000760a8c00000038399b000000730c5000000036e8f700000070230f00000035ab590000006d49d50000003452d70000006a833f0000003339f400000067cfbd000000320316000000652afb00000030e65f0000006297d40000002fbb5e0000006015330000002eba9b0000005da2190000002db1f70000005b3e950000002ca1d100000058ea120000002b9cf200000056a4aa0000002a9ba7000000546e7e00000029ba9100000052452800000028c3bc0000005029f700000027dd480000004e1d2600000026e9c60000004c1c510000002612dd0000004a297600000025300200000048438a0000002459d20000004668b90000002391be000000449a9500000022c3d900000042d8ce00000022001b0000004121e00000002132ae0000003f76a7000000207b2a0000003dd5d10000001fb2870000003c40ab0000001efa400000003ab61b0000001e48ee0000003935160000001d923800000037bde10000001cf0880000003650130000001c3fed00000034eb130000001ba0ce000000338fa40000001afceb000000323d1a0000001a6dab00000030f2aa00000019d4720000002fb0e1000000193a040000002e765f00000018a4dc0000002d43c90000001810df0000002c19860000001789890000002af64800000016ede100000029db1c000000166fad00000028c6e000000015e93600000027b863000000156b2f00000026b0dc00000014f1aa00000025af97000000146ce900000024b4f500000013fe6900000023c0de0000001382a100000022d2870000001310c200000021ea45000000129e6f000000210841000000122b26000000202bb000000011c0b10000001f547b0000001152f40000001e829f00000010e8dd0000001db53a00000010822d0000001ced13000000101bb00000001c29da0000000fbecd0000001b6b7d0000000f58330000001ab2010000000efd1200000019fda60000000e9c15000000194d9f0000000e4ef300000018a2220000000df57c00000017fb5c0000000d9e300000001758600000000d4d1800000016b9720000000cf7a3000000161e930000000ca7e20000001587680000000c5bb800000014f4790000000c0d1a0000001464dc0000000bc4d200000013d9280000000b795f00000013512a0000000b365700000012cc6e0000000aed9e000000124b690000000aa82e00000011cddd0000000a656b00000011537f0000000a216f00000010dc4b00000009e36400000010682c00000009a6090000000ff7580000000967550000000f8913000000092ec60000000f1d8d00000008f2b90000000eb51200000008b9970000000e4f2d0000000882340000000dec0b000000084cac0000000d8b82000000081a490000000d2d9200000007e6ea0000000cd23900000007b33e0000000c79220000000781d20000000c2253000000074d190000000bcdde000000071fa30000000b7bbf00000006efe20000000b2bb000000006c0b00000000addeb0000000697100000000a9251000000066cdc0000000a48b90000000640b00000000a00f600000006192f00000009bb0900000005edeb0000000976fa00000005c5bb0000000934b000000005a0e200000008f44c000000057b8000000008b56b0000000557f200000008782f0000000533f4000000083cc30000000510ab00000008029c00000004f1c500000007ca3c00000004d2a500000007938000000004b2fb000000075e1a000000049649000000072a3900000004787d00000006f7d9000000045dd000000006c6bb0000000442230000000696f50000000426f6000000066898000000040de0000000063b8700000003f416000000060fa800000003da8700000005e50200000003c2b300000005bba500000003a92900000005933f0000000392a8000000056bfa000000037b8c0000000545ba0000000363ff000000052099000000034e9700000004fc8900000003392e00000004d9150000000323fb00000004b69d000000030f8200000004952900000002f9f30000000474c300000002e6700000000454e200000002d4260000000435c600000002c13a00000004176700000002afaf00000003fa24000000029e6000000003dd9d000000028ccd00000003c1c8000000027d8100000003a68a000000026ce7000000038c39000000025e250000000372a10000000250160000000359c400000002416a0000000341630000000233c60000000329c10000000225dd0000000312e60000000217e600000002fcc6000000020a7200000002e72700000001fd0d00000002d20f00000001f03c00000002bdde00000001e34e00000002a9dd00000001d65f00000002963d00000001ca3b0000000282fb00000001bdd700000002705900000001b165000000025ead00000001a608000000024d25000000019a89000000023c59000000018f68000000022bdd0000000185f6000000021c0e000000017bd0000000020c9b00000001722a00000001fd5700000001690700000001ee52000000015ff500000001dfd600000001576e00000001d1f1000000014f0e00000001c4210000000146b400000001b6a2000000013e9c00000001a9a60000000136a1000000019d74000000012f4700000001919c00000001285100000001860f0000000121cf000000017ac8000000011aaa0000000170110000000113610000000165e5000000010d9e000000015b9200000001072a00000001516700000001008200000001478e00000000f9de000000013e2200000000f2f60000000134fe00000000ecd9000000012bb200000000e6d80000000122e500000000e0bb000000011a1c00000000daad0000000111c500000000d52b00000001097a00000000cffd00000001015900000000cace00000000f95b00000000c5a800000000f18700000000c06f00000000e9bb00000000bbb000000000e21200000000b79400000000da9f00000000b2f000000000d3a700000000ae7100000000cd6400000000a9cf00000000c75a00000000a57000000000c19c00000000a17a00000000bc1d000000009d9d00000000b79300000000997700000000b2880000000095b000000000ad9500000000921900000000a88f000000008e9800000000a406000000008af8000000009ff2000000008774000000009bb60000000083cf00000000977000000000808000000000939c000000007d2c000000008fe70000000079da000000008c2500000000767100000000885c00000000732e00000000848d000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify305 : check (it pt290 15) pt305 = true := by decide +kernel
theorem sound305 : Sound pt305 := transfer sound290 15 verify305

def pt317 : State := ⟨28715, 219, 0xd59bd553d467d299cf17ce0bcbdbc7bfc6f7c307c04fbf45bc49bbe1bba5baa1b9b1b95bb901b2f9b1a3a9c1a80fa7e5a541a36da2bfa283a279a1b39e6d987d97519747958393c3912190658e5d8a218903842d83457f3f7e0f79fb759f71cb6f8b6d6b6b336957685d658d64e161a96149608d600f5e0b5cd15bc75b3b5abf59bd586d571d54cb533f5279515550df4f9f4ec74d9b4cb54b9b4b254b054ab749f947af47514661457744cd446143e743d13f933eff3e2b3d753bdb3aad3905389538573767370b368535f33539343b3179314f308b2f6d2f192ec52e472e3d2d8f2b11299527ed24c923cd238f21ad20351f751f251ded1ccb1c9d1c691bb71a7f19eb19a718d9189317d7179d163d159314c114b114a514191371136f11ab117b114f111910930f8f0f6b0f570f110e770d9f0d7b0d5f0d270bff0b510b190ae10a410a3709c90999093f08cd0895086d081307e707bd07a906f5067705dd059704e304c5041303db03b3036d034902f502ab02790277023b01c30197018d0143013b0131012d010b00ed00eb00d300b900b100af0083006b00690065003f002f002b00290023001f0011000d0007000500030001, unpackHex 10 W 0x1355fa400000052727ed000012f95b9e0000051546b20000129e2ab7000004fef96b00001243aa21000004ecd099000011eb2e44000004da1d180000119416ca000004c5fcaf0000113edc0a000004b3674a000010ea45d50000049eb3a80000109788bf0000048eb760000010458da100000479c49200000ff5e3700000046a413b00000fa69d2a0000045583be00000f59586500000443f2f000000f0c8a1b00000433109a00000ec1e71a00000421c8dc00000e7811ea00000411a31900000e2fa372000003fff6e200000de8331c000003f0dfc600000da24456000003e16f6b00000d5d4240000003d2287800000d19eade000003c0d0fe00000cd75165000003afebf800000c962fc2000003a2c4d600000c5612d700000393c9a900000c174bed00000384f93800000bd9752d0000037686ed00000b9cb62100000367cb0a00000b6139010000035abdd500000b26e1090000034ac99f00000aed66650000033dd87200000ab54e9000000332dded00000a7de0010000032257ab00000a4790c900000317aa9b00000a11f74e0000030a9cad000009dd9c5c000002fc7932000009aa1741000002f2add5000009779bd5000002e3e0e700000945b27e000002d8f5f000000914fa48000002cd0fdc000008e50a86000002c10965000008b5f427000002b53e3c00000887bf91000002aa0e400000085a9bc7000002a093650000082de9800000029339c7000008024d730000028928d4000007d76a1a0000027e3b7d000007ad7921000002724c440000078442930000026897270000075c20400000025deb4b00000734817f00000252fb430000070ddbcc000002490b06000006e7afc30000023f93fc000006c2671e00000235801b0000069dadb10000022b44cb00000679d5570000022308970000065692b500000217cc340000063415cf0000020f562800000612476900000205a7b1000005f10d42000001fc0772000005d09859000001f37d71000005b0cb3f000001e9b1ae00000591a955000001e23f53000005733037000001d8043b000005555d99000001d1adb000000537f7a9000001c87c600000051b5a24000001bf9741000004ff1f77000001b7b439000004e392c3000001af7d85000004c867b6000001a77f57000004ade2980000019e905800000493c252000001983e240000047a37a0000001901e49000004612bb40000018872fe00000448a43a00000180d3f8000004308a0700000179ee5600000418ed1700000172a62600000401c5080000016c5f5d000003eaf9e100000165694f000003d4cd4e0000015ecd5a000003bee97100000158293b000003a994fe000001516e4700000394947d0000014b7c9200000380072d00000144b7680000036be7ec0000013e9211000003581c7500000138489100000344c67f00000133083500000331c49d0000012cc26c0000031f3379000001270aaf0000030ceeff00000120cf68000002fb1d0c0000011b7de4000002e99e5d000001157c54000002d879e0000001108c79000002c7b64c0000010a68fa000002b7417000000105d7fa000002a7325e000001005ee5000002976ad4000000fb8ab10000028813f6000000f63c3a00000278fa27000000f213d70000026a3853000000ed31060000025bcbf2000000e81bd10000024d9f5c000000e34bb10000023fd116000000df384b00000232434e000000daa0d4000002250d6e000000d61650000002181a14000000d1930c0000020b737e000000cd8def000001ff1c15000000c95279000001f30128000000c530a5000001e73134000000c1477f000001dba13b000000bd5688000001d054ed000000b93344000001c54bae000000b570b6000001ba781c000000b1b419000001afe995000000ae1ea5000001a58fa1000000aa075d0000019b72d6000000a6b6e0000001918dc9000000a328cc00000187e277000000a009900000017e706a0000009c4d8e00000175314100000099531b0000016c2d2600000095f631000001635f3300000092ec930000015ac5a40000008fc6dc0000015261830000008ce49c0000014a2c5f0000008985f600000142297e00000086bf3c0000013a54a6000000840c3a00000132aaf500000081328a0000012b333d0000007e886200000123de730000007bc38b0000011cb99300000079320500000115c13e000000769fdb0000010ef00c000000745a6a000001084bae00000071e14100000101cb3a0000006f99cd000000fb75500000006d263e000000f545ae0000006ae653000000ef367c000000688676000000e9510c0000006661c0000000e38c55000000642e1a000000ddecc7000000622b32000000d872c70000006003e2000000d316610000005e03f2000000cddf5d0000005bbc17000000c8c6af00000059eb02000000c3cebf00000057fb9a000000bef55d000000561e31000000ba3665000000542ca6000000b595340000005267b0000000b11318000000509792000000acab3b0000004ed028000000a860cc0000004d1891000000a430fe0000004b52ae000000a01bf800000049c6be0000009c232a000000480620000000983d6a0000004681470000009472ac00000044e2e600000090bd6f0000004374fe0000008d1faa00000041e47b00000089964f0000004071b300000086202e0000003ef77e00000082c0610000003d8e100000007f75920000003c405b0000007c3d3b0000003ad55d0000007919f30000003987ee000000760a8c00000038399b000000730c5000000036e8f700000070230f00000035ab590000006d49d50000003452d70000006a833f0000003339f400000067cfbd000000320316000000652afb00000030e65f0000006297d40000002fbb5e0000006015330000002eba9b0000005da2190000002db1f70000005b3e950000002ca1d100000058ea120000002b9cf200000056a4aa0000002a9ba7000000546e7e00000029ba9100000052452800000028c3bc0000005029f700000027dd480000004e1d2600000026e9c60000004c1c510000002612dd0000004a297600000025300200000048438a0000002459d20000004668b90000002391be000000449a9500000022c3d900000042d8ce00000022001b0000004121e00000002132ae0000003f76a7000000207b2a0000003dd5d10000001fb2870000003c40ab0000001efa400000003ab61b0000001e48ee0000003935160000001d923800000037bde10000001cf0880000003650130000001c3fed00000034eb130000001ba0ce000000338fa40000001afceb000000323d1a0000001a6dab00000030f2aa00000019d4720000002fb0e1000000193a040000002e765f00000018a4dc0000002d43c90000001810df0000002c19860000001789890000002af64800000016ede100000029db1c000000166fad00000028c6e000000015e93600000027b863000000156b2f00000026b0dc00000014f1aa00000025af97000000146ce900000024b4f500000013fe6900000023c0de0000001382a100000022d2870000001310c200000021ea45000000129e6f000000210841000000122b26000000202bb000000011c0b10000001f547b0000001152f40000001e829f00000010e8dd0000001db53a00000010822d0000001ced13000000101bb00000001c29da0000000fbecd0000001b6b7d0000000f58330000001ab2010000000efd1200000019fda60000000e9c15000000194d9f0000000e4ef300000018a2220000000df57c00000017fb5c0000000d9e300000001758600000000d4d1800000016b9720000000cf7a3000000161e930000000ca7e20000001587680000000c5bb800000014f4790000000c0d1a0000001464dc0000000bc4d200000013d9280000000b795f00000013512a0000000b365700000012cc6e0000000aed9e000000124b690000000aa82e00000011cddd0000000a656b00000011537f0000000a216f00000010dc4b00000009e36400000010682c00000009a6090000000ff7580000000967550000000f8913000000092ec60000000f1d8d00000008f2b90000000eb51200000008b9970000000e4f2d0000000882340000000dec0b000000084cac0000000d8b82000000081a490000000d2d9200000007e6ea0000000cd23900000007b33e0000000c79220000000781d20000000c2253000000074d190000000bcdde000000071fa30000000b7bbf00000006efe20000000b2bb000000006c0b00000000addeb0000000697100000000a9251000000066cdc0000000a48b90000000640b00000000a00f600000006192f00000009bb0900000005edeb0000000976fa00000005c5bb0000000934b000000005a0e200000008f44c000000057b8000000008b56b0000000557f200000008782f0000000533f4000000083cc30000000510ab00000008029c00000004f1c500000007ca3c00000004d2a500000007938000000004b2fb000000075e1a000000049649000000072a3900000004787d00000006f7d9000000045dd000000006c6bb0000000442230000000696f50000000426f6000000066898000000040de0000000063b8700000003f416000000060fa800000003da8700000005e50200000003c2b300000005bba500000003a92900000005933f0000000392a8000000056bfa000000037b8c0000000545ba0000000363ff000000052099000000034e9700000004fc8900000003392e00000004d9150000000323fb00000004b69d000000030f8200000004952900000002f9f30000000474c300000002e6700000000454e200000002d4260000000435c600000002c13a00000004176700000002afaf00000003fa24000000029e6000000003dd9d000000028ccd00000003c1c8000000027d8100000003a68a000000026ce7000000038c39000000025e250000000372a10000000250160000000359c400000002416a0000000341630000000233c60000000329c10000000225dd0000000312e60000000217e600000002fcc6000000020a7200000002e72700000001fd0d00000002d20f00000001f03c00000002bdde00000001e34e00000002a9dd00000001d65f00000002963d00000001ca3b0000000282fb00000001bdd700000002705900000001b165000000025ead00000001a608000000024d25000000019a89000000023c59000000018f68000000022bdd0000000185f6000000021c0e000000017bd0000000020c9b00000001722a00000001fd5700000001690700000001ee52000000015ff500000001dfd600000001576e00000001d1f1000000014f0e00000001c4210000000146b400000001b6a2000000013e9c00000001a9a60000000136a1000000019d74000000012f4700000001919c00000001285100000001860f0000000121cf000000017ac8000000011aaa0000000170110000000113610000000165e5000000010d9e000000015b9200000001072a00000001516700000001008200000001478e00000000f9de000000013e2200000000f2f60000000134fe00000000ecd9000000012bb200000000e6d80000000122e500000000e0bb000000011a1c00000000daad0000000111c500000000d52b00000001097a00000000cffd00000001015900000000cace00000000f95b00000000c5a800000000f18700000000c06f00000000e9bb00000000bbb000000000e21200000000b79400000000da9f00000000b2f000000000d3a700000000ae7100000000cd6400000000a9cf00000000c75a00000000a57000000000c19c00000000a17a00000000bc1d000000009d9d00000000b79300000000997700000000b2880000000095b000000000ad9500000000921900000000a88f000000008e9800000000a406000000008af8000000009ff2000000008774000000009bb60000000083cf00000000977000000000808000000000939c000000007d2c000000008fe70000000079da000000008c2500000000767100000000885c00000000732e00000000848d000000006fe700000000811d000000006cc9000000007da70000000069d2000000007a190000000067000000000076aa00000000644e00000000733600000000619a000000006fdb000000005f2e000000006ca7000000005cb6000000006990000000005a7b0000000066a900000000584a0000000063e10000000056250000000061240000000053f1000000005e9a0000000051e5000000005c17000000004fe20000000059d6000000004df900000000579a000000004c0100000000556b000000004a5500000000533400000000489500000000511d0000000046d9000000004f1500000000452f000000004d150000000043b6000000004b2b00000000422900000000498300000000406e00000000479f000000003ec70000000045e9000000003d3d00000000444b000000003bbf0000000042ca000000003a320000000041110000000038be000000003f4700000000376f000000003db8000000003642000000003c2f000000003522000000003a9e0000000033f40000000039170000000032a60000000037bd00000000315400000000367900000000303300000000354f000000002f18000000003417000000002e2f0000000032cd000000002d43000000003170000000002c35000000003044000000002b1a000000002f21000000002a0b000000002e2f000000002900000000002d400000000027ec000000002c230000000026f8000000002b030000000025f70000000029eb0000000024ec0000000028de0000000023ff0000000027d100000000232b0000000026d00000000022370000000025c000000000215e0000000024ba00000000207c0000000023c5000000001fa00000000022e4000000001ee00000000021f2000000001e15000000002109000000001d59000000002027000000001c9d000000001f55000000001bf7000000001e8b000000001b58000000001db9000000001aa2000000001cee0000000019fd000000001c56000000001974000000001ba40000000018da000000001af9000000001856000000001a470000000017c10000000019a800000000174200000000190e0000000016ac00000000188300000000161c0000000017ea00000000158c0000000017620000000015070000000016c600000000149200000000163200000000141a0000000015a00000000013b200000000151900000000134c00000000149c0000000012e000000000141f0000000012670000000013b50000000011ec00000000134c00000000117d0000000012d90000000011290000000012620000000010c80000000011dd00000000106500000000117000000000100c000000001116000000000fa30000000010b4000000000f56000000001054000000000f06000000000fef000000000eb9000000000f8a000000000e6c000000000f37000000000e1b000000000ee9000000000dbc000000000e92000000000d72000000000e45000000000d36000000000dea000000000cf1000000000d98000000000cad000000000d51000000000c5f000000000d0e000000000c08000000000cc0000000000bc2000000000c74000000000b6d000000000c1e000000000b2a000000000bd1000000000aeb000000000b83000000000ab2000000000b31000000000a6a000000000af0000000000a37000000000ab60000000009ff000000000a6b0000000009c3000000000a3700000000098c0000000009fd0000000009590000000009be0000000009250000000009830000000008f400000000094a0000000008bf00000000091b0000000008920000000008e40000000008660000000008ae00000000083800000000088300000000080a0000000008540000000007e10000000008250000000007bb0000000007f50000000007970000000007ca0000000007740000000007a800000000074a00000000078300000000071e0000000007550000000006f400000000072b0000000006d60000000006f90000000006a80000000006da00000000067f0000000006ac00000000065d00000000068300000000063d00000000065d00000000061a00000000063c0000000005e80000000006110000000005c80000000005e20000000005ab0000000005c30000000005870000000005a400000000056b00000000058100000000054800000000056100000000052700000000053d0000000005020000000005190000000004e20000000004f20000000004c60000000004d80000000004b20000000004be0000000004950000000004a200000000047d00000000048700000000045f00000000046900000000044200000000044900000000042a00000000042f0000000004100000000004170000000003fe0000000004020000000003e30000000003e60000000003d40000000003d40000000003be0000000003bb0000000003a70000000003a700000000039100000000038f00000000037b00000000037200000000036900000000036200000000035600000000034f00000000034500000000033c00000000033600000000032b00000000032100000000031400000000030e0000000003030000000003000000000002f30000000002f20000000002e30000000002e30000000002d40000000002d40000000002c10000000002c10000000002af0000000002af0000000002a40000000002a400000000029100000000029100000000028100000000028100000000027600000000027600000000026c00000000026c00000000026000000000026000000000025600000000025600000000024700000000024700000000023e00000000023e00000000023400000000023400000000022b00000000022b00000000021f00000000021f00000000021400000000021400000000020a00000000020a0000000001fd0000000001fd0000000001f10000000001f10000000001e30000000001e30000000001d70000000001d70000000001cb0000000001cb0000000001be0000000001be0000000001b70000000001b70000000001ac0000000001ac0000000001a40000000001a400000000019d00000000019d00000000019300000000019300000000018c00000000018c00000000018600000000018600000000018100000000018100000000017700000000017700000000016f00000000016f00000000016800000000016800000000015e00000000015e00000000015600000000015600000000014b00000000014b00000000014200000000014200000000013e00000000013e00000000013900000000013900000000013400000000013400000000013000000000013000000000012c00000000012c00000000012b00000000012b00000000012600000000012600000000012200000000012200000000011b00000000011b00000000011700000000011700000000011200000000011200000000010e00000000010e0000000001080000000001080000000001040000000001040000000001000000000001000000000000f60000000000f60000000000f50000000000f50000000000ed0000000000ed0000000000eb0000000000eb0000000000ea0000000000ea0000000000e70000000000e70000000000e20000000000e20000000000e00000000000e0 .nil⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem verify317 : check (it pt305 12) pt317 = true := by decide +kernel
theorem sound317 : Sound pt317 := transfer sound305 12 verify317

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem close_num :
    pt317.dat.u.hiAt (W-1) ≤ X 213 ∧ pt317.dat.u.hiAt 212 ≤ pt317.g+1 ∧
    unitScore * (16 * (X W)^2 + 1) < (scoreU pt317.dat).val := by decide +kernel

end OMA.S_oeis_a341883

open OMA.S_oeis_a341883

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a341883.main) :=
  conclude sound317 close_num.1 close_num.2.1 close_num.2.2
