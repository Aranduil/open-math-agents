import OMAStatements.S_oeis_a399907_c2

-- Credit: @vavo
-- Separate existence from coverage below earlier omissions. No formula for
-- the missed label, nor a prescribed order for the row, is assumed.
namespace OMA.R_oeis_a399907_c2_R1
open OMA.S_oeis_a399907_c2 Finset

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ x : ℕ, 0 < x ∧ ∀ k, row n k ≠ x

def H2 : Prop := ∀ n r : ℕ, 2 ≤ r → r < n → ∀ m : ℕ, (∀ k, row r k ≠ m) →
    ∀ x y : ℕ, 0 < x → x < y → y ≤ m → ∃ k, row n k = x ∨ row n k = y

lemma eventually_above {a : ℕ → ℕ} (ha : Function.Injective a) (B : ℕ) :
    ∃ L, ∀ k ≥ L, B < a k := by
  have aux : ∀ b : ℕ, ∃ L, ∀ k ≥ L, b ≤ a k := by
    intro b
    induction b with
    | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨L,h⟩ := ih
      by_cases e : ∃ i, a i = b
      · obtain ⟨i,hi⟩ := e
        refine ⟨L+i+1, fun k hk => ?_⟩
        have := h k (by omega)
        have ne : a k ≠ a i := fun e => (show k ≠ i by omega) (ha e)
        omega
      · exact ⟨L, fun k hk => Nat.lt_of_le_of_ne (h k hk) (fun he => e ⟨k, he.symm⟩)⟩
  exact aux (B+1)

lemma bounded_peak (p : ℕ → Prop) (B : ℕ) (hit : ∃ d, p d) (bd : ∀ d, p d → d ≤ B) :
    ∃ d, p d ∧ ∀ e, p e → e ≤ d := by
  induction B with
  | zero => obtain ⟨d,h⟩ := hit; exact ⟨d,h,fun e he => (bd e he).trans (Nat.zero_le _)⟩
  | succ B ih =>
    by_cases h : p (B+1)
    · exact ⟨_,h,bd⟩
    · apply ih
      intro d hd
      have := bd d hd
      have : d ≠ B+1 := fun he => h (he ▸ hd)
      omega

lemma cover_sum {A C : Finset ℕ} {j : ℕ} (h : ∀ b ≤ j, b ∈ A ∨ b ∈ C) :
    (∑ b ∈ range (j+1), b) ≤ (∑ b ∈ A, b) + ∑ b ∈ C, b := by
  have hs : range (j+1) ⊆ A ∪ C := fun b hb => mem_union.mpr (h b (Nat.le_of_lt_succ (mem_range.mp hb)))
  have hle := sum_le_sum_of_subset (f := fun b => b) hs
  have : (∑ b ∈ A ∪ C, b) + (∑ b ∈ A ∩ C, b) = (∑ b ∈ A, b) + ∑ b ∈ C, b := sum_union_inter
  omega

-- At a maximum late deficit d, a step larger than j+1 would mean
-- that an entire interval of smaller labels had already been used.
-- Their sum is too large. A shorter step would increase the deficit.
lemma late_record {a : ℕ → ℕ} {M N : ℕ} {F : Set ℕ} {T P : ℕ → ℕ}
    (step : ∀ j, T (j+1) = T j + (j+1)) (mono : Monotone T)
    (band : ∀ s ∈ F, N ≤ s → ∃ j, s ≤ T j ∧ T j ≤ s + M)
    (pstep : ∀ k, P (k+1) = P k + a k)
    (x L : ℕ) (big : ∀ k ≥ L, N ≤ P k ∧ x + M < a k ∧ T (T (x+M)+M+x+2) < P k)
    (hit : ∀ k ≥ L, P k + x ∈ F)
    (used : ∀ k b, 0 < b → b < a k → P k + b ∉ F → ∃ i < k, a i = b)
    (sumT : ∀ j, T j = ∑ b ∈ range (j+1), b)
    (sumP : ∀ k, P k = ∑ b ∈ (range k).image a, b)
    (C : ℕ) (hc : M ≤ C)
    (bad : ∃ k ≥ L, ∃ j, P k + C < T j ∧ T j ≤ P k + x + M) :
    ∃ k ≥ L, ∃ j, P k + C < T j ∧ T j ≤ P k + x + M ∧
      (∀ t, a (k+t) = j+1+t) ∧
      ∀ b, x+M < b → b ≤ j → ∃ i < k, a i = b := by
  let W := fun d => ∃ k ≥ L, ∃ j, P k + d = T j ∧ C < d ∧ d ≤ x + M
  have w : ∃ d, W d := by
    obtain ⟨k,hk,j,h1,h2⟩ := bad
    exact ⟨T j - P k, k,hk,j,by omega,by omega,by omega⟩
  obtain ⟨d,⟨k,hk,j,eq,dm,dx⟩,maxd⟩ :=
    bounded_peak W (x+M) w (by rintro e ⟨_,_,_,_,_,he⟩; exact he)
  have next : ∀ i ≥ L, ∀ q, P i + d = T q →
      a i = q+1 ∧ ∀ b, x+M < b → b ≤ q → ∃ t < i, a t = b := by
    intro i hi q e
    obtain ⟨pn,ai,sz⟩ := big i hi
    have large : T (x+M)+M+x+2 < q := lt_of_not_ge fun h => by
      have := mono h
      omega
    have st := step q
    have avail : ∀ b, x+M < b → b ≤ q+1 → b < a i → ∃ t < i, a t = b := by
      intro b hb hu h
      apply used i b (by omega) h
      intro f
      obtain ⟨l, hl, hh⟩ := band _ f (by omega)
      rcases le_or_gt l q with hq | hq
      · have := mono hq
        omega
      · have := mono (show q+1 ≤ l from hq)
        omega
    have upper : a i ≤ q+1 := by
      by_contra! h
      have he := cover_sum (A := (range i).image a) (C := range (x+M+1)) (j := q+1) (by
        intro b hb
        by_cases hl : b ≤ x+M
        · exact Or.inr (mem_range.mpr (by omega))
        obtain ⟨t,ht,et⟩ := avail b (by omega) hb (by omega)
        exact Or.inl (mem_image.mpr ⟨t,mem_range.mpr ht,et⟩))
      rw [← sumT, ← sumP, ← sumT] at he
      omega
    have ps := pstep i
    obtain ⟨l,lo,up⟩ := band _ (hit (i+1) (by omega)) (by omega)
    have lj : q < l := lt_of_not_ge fun h => by have := mono h; omega
    have ll := mono (show q+1 ≤ l from lj)
    have hb := maxd (T (q+1) - P (i+1)) ⟨i+1,by omega,q+1,by omega,by omega,by omega⟩
    exact ⟨by omega, fun b h1 h2 => avail b h1 (by omega) (by omega)⟩
  refine ⟨k,hk,j,by omega,by omega,?_,(next k hk j eq).2⟩
  have ind : ∀ t, P (k+t) + d = T (j+t) := by
    intro t
    induction t with
    | zero => exact eq
    | succ t ih =>
      rw [← Nat.add_assoc, pstep, (next (k+t) (by omega) (j+t) ih).1, ← Nat.add_assoc j, step]
      omega
  intro t
  have := (next (k+t) (by omega) (j+t) (ind t)).1
  omega

lemma late_cover {a : ℕ → ℕ} (B x : ℕ) (one : ∀ b, 0 < b → (∀ i, a i ≠ b) → b = x) :
    ∃ L, ∀ k ≥ L, ∀ b ≤ B, b = 0 ∨ b = x ∨ ∃ i < k, a i = b := by
  induction B with
  | zero => exact ⟨0,fun _ _ _ h => Or.inl (by omega)⟩
  | succ B ih =>
    obtain ⟨L,h⟩ := ih
    by_cases e : ∃ i, a i = B+1
    · obtain ⟨i,hi⟩ := e
      refine ⟨L+i+1,fun k hk b hb => ?_⟩
      rcases eq_or_lt_of_le hb with rfl | lt
      · exact Or.inr (Or.inr ⟨i,by omega,hi⟩)
      exact h k (by omega) b (by omega)
    · refine ⟨L,fun k hk b hb => ?_⟩
      rcases eq_or_lt_of_le hb with rfl | lt
      · exact Or.inr (Or.inl (one _ (by omega) (fun i hi => e ⟨i,hi⟩)))
      exact h k hk b (by omega)

-- M bounds the distances of old partial sums below triangular numbers.
-- Two omissions would force the larger one into [1,M]. After uniqueness,
-- the same argument propagates the bound with only the new omission added
-- to the set of candidate maxima.
lemma propagate {a : ℕ → ℕ} {M N : ℕ} {F : Set ℕ} {T : ℕ → ℕ}
    (step : ∀ j, T (j+1) = T j + (j+1)) (mono : Monotone T)
    (sumT : ∀ j, T j = ∑ b ∈ range (j+1), b)
    (band : ∀ s ∈ F, N ≤ s → ∃ j, s ≤ T j ∧ T j ≤ s + M)
    (G : ∀ k, IsLeast {m : ℕ | 0 < m ∧ (∀ i < k, a i ≠ m) ∧
      (∑ i ∈ range k, a i) + m ∉ F} (a k))
    (small : ∀ x y, 0 < x → x < y → y ≤ M → ∃ k, a k = x ∨ a k = y)
    (x : ℕ) (hx : 0 < x) (miss : ∀ k, a k ≠ x) :
    (∀ y, 0 < y → (∀ k, a k ≠ y) → y = x) ∧
    ∃ N', ∀ s ∈ psums a, N' ≤ s → ∃ j, s ≤ T j ∧ T j ≤ s + max M x := by
  let P := fun k => ∑ i ∈ range k, a i
  have ps : ∀ k, P (k+1) = P k + a k := fun _ => sum_range_succ _ _
  have inj : Function.Injective a := by
    intro i k e
    rcases lt_trichotomy i k with h | h | h
    · exact ((G k).1.2.1 i h e).elim
    · exact h
    · exact ((G i).1.2.1 k h e.symm).elim
  have sp : ∀ k, P k = ∑ b ∈ (range k).image a, b := by
    intro k
    exact (sum_image (f := fun b => b) inj.injOn).symm
  have pm : StrictMono P := strictMono_nat_of_lt_succ fun k => by
    have pos := (G k).1.1
    rw [ps]
    exact Nat.lt_add_of_pos_right pos
  have used : ∀ k b, 0 < b → b < a k → P k + b ∉ F → ∃ i < k, a i = b := by
    intro k b hb h f
    by_contra! u
    exact h.not_ge ((G k).2 (show b ∈ _ from ⟨hb,u,f⟩))
  have block : ∀ z, 0 < z → (∀ i, a i ≠ z) → ∀ k, z < a k → P k + z ∈ F := by
    intro z hz hz' k h
    by_contra hn
    obtain ⟨i,_,hi⟩ := used k z hz h hn
    exact hz' i hi
  have big : ∀ z : ℕ, ∃ L, ∀ k ≥ L, N ≤ P k ∧ z + M < a k ∧ T (T (z+M)+M+z+2) < P k := by
    intro z
    obtain ⟨L,h⟩ := eventually_above inj (z+M)
    refine ⟨L+N+T (T (z+M)+M+z+2)+1, fun k hk => ?_⟩
    have hpk : k ≤ P k := pm.id_le k
    exact ⟨by omega,h k (by omega),by omega⟩
  have unique : ∀ y, 0 < y → (∀ k, a k ≠ y) → y = x := by
    intro y hy my
    by_contra ne
    let z := max x y
    let u := min x y
    have pair : (u = x ∧ z = y) ∨ (u = y ∧ z = x) := by unfold u z; omega
    have mz : ∀ k, a k ≠ z := by rcases pair with h|h <;> rw [h.2] <;> assumption
    have mu : ∀ k, a k ≠ u := by rcases pair with h|h <;> rw [h.1] <;> assumption
    have uz : u < z := by unfold u z; omega
    have hu : 0 < u := by unfold u; omega
    have zm : M < z := by
      by_contra! e
      obtain ⟨i,h|h⟩ := small u z hu uz e
      · exact mu i h
      · exact mz i h
    obtain ⟨L,large⟩ := big z
    have hit : ∀ k ≥ L, P k + z ∈ F := fun k h => block z (by omega) mz k (by have := (large k h).2.1; omega)
    obtain ⟨l,lo,hi⟩ := band _ (hit L le_rfl) (by have := (large L le_rfl).1; omega)
    obtain ⟨k,hk,j,d1,d2,tail,_⟩ := late_record step mono band ps z L large hit used sumT sp M le_rfl
      ⟨L,le_rfl,l,by omega,hi⟩
    have sub : ∀ i < k, a i ≤ j := by
      intro i h
      by_contra! e
      have et := tail (a i - (j+1))
      have := inj (show a (k+(a i-(j+1))) = a i by omega)
      omega
    have q := large k hk
    have zj : z ≤ j := by
      by_contra! h
      have := mono (show j ≤ T (z+M)+M+z+2 by omega)
      omega
    let A := (range k).image a
    have nu : u ∉ A := by
      intro h
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact mu i hi
    have nz : z ∉ insert u A := by
      intro h
      rcases mem_insert.mp h with e|h
      · omega
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact mz i hi
    have ss : insert z (insert u A) ⊆ range (j+1) := by
      intro b hb
      apply mem_range.mpr
      rcases mem_insert.mp hb with rfl|hb
      · omega
      rcases mem_insert.mp hb with rfl|hb
      · omega
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact Nat.lt_succ_of_le (sub i (mem_range.mp hi))
    have he := sum_le_sum_of_subset (f := fun b => b) ss
    rw [sum_insert nz, sum_insert nu, ← sumT] at he
    change z + (u + ∑ b ∈ (range k).image a, b) ≤ T j at he
    rw [← sp] at he
    obtain ⟨t,tl,th⟩ := band _ (block u hu mu k (by omega)) (by omega)
    rcases le_or_gt j t with h|h
    · have := mono h
      omega
    · have := mono (show t+1 ≤ j from h)
      have := step t
      have g : T (z+M)+M+z+2 < t := lt_of_not_ge fun ht => by
        have := mono ht
        omega
      omega
  refine ⟨unique,?_⟩
  obtain ⟨L,large⟩ := big x
  obtain ⟨U,cover⟩ := late_cover (x+M) x unique
  have hit : ∀ k ≥ L+U, P k + x ∈ F := fun k h =>
    block x hx miss k (by have := (large k (by omega)).2.1; omega)
  refine ⟨P (L+U),?_⟩
  rintro s ⟨i,rfl⟩ hs
  change P (L+U) ≤ P (i+1) at hs
  have hi := pm.le_iff_le.mp hs
  obtain ⟨j,jl,ju⟩ := band _ (hit _ hi) (by have := (large (i+1) (by omega)).1; omega)
  change ∃ j, P (i+1) ≤ T j ∧ T j ≤ P (i+1) + max M x
  refine ⟨j,by omega,?_⟩
  by_contra! bad
  obtain ⟨k,hk,q,d1,d2,_,filled⟩ := late_record step mono band ps x (L+U)
    (fun k h => large k (by omega)) hit used sumT sp (max M x) (le_max_left _ _) ⟨i+1,hi,j,by omega,ju⟩
  have he := cover_sum (A := (range k).image a) (C := {0,x}) (j := q) (by
    intro b hb
    by_cases h : b ≤ x+M
    · rcases cover k (by omega) b h with h|h|⟨t,ht,e⟩
      · exact Or.inr (by simp [h])
      · exact Or.inr (by simp [h])
      exact Or.inl (mem_image.mpr ⟨t,mem_range.mpr ht,e⟩)
    obtain ⟨t,ht,e⟩ := filled b (by omega) hb
    exact Or.inl (mem_image.mpr ⟨t,mem_range.mpr ht,e⟩))
  rw [← sumT, ← sp] at he
  simp [Ne.symm (Nat.ne_of_gt hx)] at he
  omega

lemma list_row (F : Set ℕ) (k : ℕ) :
    pre F k = (List.range k).map (rowWith F) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have len : (pre F k).length = k := by simp [ih]
    have h : rowWith F k = sInf {m : ℕ | 0 < m ∧ m ∉ pre F k ∧ (pre F k).sum + m ∉ F} := by
      unfold rowWith
      rw [pre, List.getD_append_right _ _ _ _ (by omega),len,Nat.sub_self]
      rfl
    rw [pre, List.range_succ, List.map_append, List.map_singleton,h,← ih]

lemma row_least {F : Set ℕ} {T : ℕ → ℕ} {N M : ℕ}
    (step : ∀ j, T (j+1) = T j + (j+1)) (mono : StrictMono T)
    (band : ∀ s ∈ F, N ≤ s → ∃ j, s ≤ T j ∧ T j ≤ s + M) (k : ℕ) :
    IsLeast {m : ℕ | 0 < m ∧ (∀ i < k, rowWith F i ≠ m) ∧
      (∑ i ∈ range k, rowWith F i) + m ∉ F} (rowWith F k) := by
  have len : (pre F k).length = k := by simp [list_row]
  have sum : (pre F k).sum = ∑ i ∈ range k, rowWith F i := by
    clear len
    rw [list_row]
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ];simp
  have h : rowWith F k = sInf {m : ℕ | 0 < m ∧ m ∉ pre F k ∧ (pre F k).sum + m ∉ F} := by
    unfold rowWith
    rw [pre, List.getD_append_right _ _ _ _ (by omega),len,Nat.sub_self]
    rfl
  have mem : ∀ m, m ∉ pre F k ↔ ∀ i < k, rowWith F i ≠ m := by
    intro m
    simp [list_row]
  rw [← sum]
  simp_rw [← mem]
  rw [h]
  apply isLeast_csInf
  let p := (pre F k).sum
  let j := p+p+N+M+1
  have hj : p+p+N+M+1 ≤ T j := mono.id_le j
  refine ⟨T j+1-p, by omega, ?_, ?_⟩
  · intro he
    have := List.single_le_sum (fun b _ => Nat.zero_le b) _ he
    change T j + 1 - p ≤ p at this
    omega
  · change p + (T j + 1 - p) ∉ F
    intro hf
    obtain ⟨l,lo,hi⟩ := band _ hf (by omega)
    have lt : j < l := lt_of_not_ge fun hl => by have := mono.monotone hl; omega
    have := mono.monotone (show j+1 ≤ l from lt)
    rw [step] at this
    unfold j at *
    omega

lemma first (k : ℕ) : rowWith (forb 0) k = k+1 := by
  let T := fun j => ∑ b ∈ range (j+1), b
  have step : ∀ j, T (j+1) = T j + (j+1) := fun _ => sum_range_succ _ _
  have mono : StrictMono T := strictMono_nat_of_lt_succ fun j => by rw [step]; omega
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have G := row_least (F := forb 0) (M := 0) (N := 0) step mono (by simp [forb]) k
    have upper : rowWith (forb 0) k ≤ k+1 := by
      refine G.2 (show k+1 ∈ _ from ⟨by omega,?_,by simp [forb]⟩)
      intro i hi
      rw [ih i hi]
      omega
    have pos := G.1.1
    by_contra h
    have lt : rowWith (forb 0) k - 1 < k := by omega
    have e := ih _ lt
    exact G.1.2.1 _ lt (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399907_c2.main := by
  intro existsMiss pair
  let T := fun j => ∑ b ∈ range (j+1), b
  have step : ∀ j, T (j+1) = T j + (j+1) := fun _ => sum_range_succ _ _
  have mono : StrictMono T := strictMono_nat_of_lt_succ fun j => by rw [step]; omega
  have ind : ∀ n, (2 ≤ n+1 → ∃! m : ℕ, 0 < m ∧ ∀ k, row (n+1) k ≠ m) ∧
      ∃ M N : ℕ, (M = 0 ∨ ∃ r, 2 ≤ r ∧ r ≤ n+1 ∧ ∀ k, row r k ≠ M) ∧
        ∀ s ∈ forb (n+1), N ≤ s → ∃ j, s ≤ T j ∧ T j ≤ s + M := by
    intro n
    induction n with
    | zero =>
      refine ⟨by omega,0,0,Or.inl rfl,?_⟩
      intro s hs _
      rw [forb] at hs
      rcases hs with h|⟨i,rfl⟩
      · simp [forb] at h
      refine ⟨i+1,?_⟩
      simp_rw [first]
      unfold T
      rw [sum_range_succ' (fun b => b) (i+1)]
      simp
    | succ n ih =>
      obtain ⟨_,M,N,origin,band⟩ := ih
      obtain ⟨x,hx,mx⟩ := existsMiss (n+2) (by omega)
      have small : ∀ b c : ℕ, 0 < b → b < c → c ≤ M → ∃ k, row (n+2) k = b ∨ row (n+2) k = c := by
        intro b c hb hbc hc
        rcases origin with h|⟨r,hr,hrn,hm⟩
        · omega
        exact pair _ r hr (by omega) M hm b c hb hbc hc
      have G := row_least step mono band
      obtain ⟨one,U,more⟩ := propagate step mono.monotone (fun _ => rfl) band G small x hx mx
      refine ⟨fun _ => ⟨x,⟨hx,mx⟩,fun y hy => one y hy.1 hy.2⟩,max M x,max N U,?_,?_⟩
      · rcases le_total M x with h|h
        · rw [max_eq_right h]
          exact Or.inr ⟨n+2,by omega,le_rfl,mx⟩
        rw [max_eq_left h]
        rcases origin with h|⟨r,hr,hrn,hm⟩
        · exact Or.inl h
        exact Or.inr ⟨r,hr,by omega,hm⟩
      · intro s hs h
        rw [forb] at hs
        rcases hs with hs|hs
        · obtain ⟨j,hj,hj'⟩ := band s hs (by omega)
          exact ⟨j,hj,by omega⟩
        exact more s hs (by omega)
  rintro (_|n) hn
  · omega
  exact (ind n).1 hn

end OMA.R_oeis_a399907_c2_R1
