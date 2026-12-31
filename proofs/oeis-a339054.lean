import OMAStatements.S_oeis_a339054

open Real OMA.S_oeis_a339054
open scoped goldenRatio

noncomputable def B (x : ℝ) : ℤ := if 2 - φ ≤ Int.fract x then 1 else 0

lemma key (x : ℝ) : ⌊x + φ⌋ - ⌊x⌋ - 1 =
    B x := by
  unfold B
  have h1 := one_lt_goldenRatio
  have h2 := goldenRatio_lt_two
  have hf0 := Int.fract_nonneg x
  have hf1 := Int.fract_lt_one x
  have hx : x + φ = (Int.fract x + φ) + (⌊x⌋ : ℤ) := by
    rw [Int.fract]; ring
  rw [hx, Int.floor_add_intCast]
  split_ifs with h
  · have : ⌊Int.fract x + φ⌋ = 2 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    omega
  · have : ⌊Int.fract x + φ⌋ = 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    omega

lemma U (n : ℕ) : u n = B ((2 * n : ℕ) * φ) := by
  rw [u, ← key]; push_cast; ring_nf
lemma V (n : ℕ) : v n = B ((2 * n + 1 : ℕ) * φ) := by
  rw [v, ← key]; push_cast; ring_nf

lemma shift (m : ℕ) (x : ℝ) : B (Nat.fib m * φ + x) = B (x + -ψ^m) := by
  rw [show (Nat.fib m:ℝ)*φ+x = (x + -ψ^m) + Nat.fib (m+1) by
    linarith [fib_succ_sub_goldenRatio_mul_fib m]]
  simp [B]

lemma fib_even_iff (n : ℕ) : Even (Nat.fib n) ↔ 3 ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp
    | 2, _ => simp [Nat.fib_two]
    | k + 3, ih =>
      have h : Nat.fib (k + 3) = 2 * Nat.fib (k + 1) + Nat.fib k := by
        rw [show k + 3 = (k + 1) + 2 by ring, Nat.fib_add_two, Nat.fib_add_two]; ring
      rw [h, show 3 ∣ k + 3 ↔ 3 ∣ k by omega, ← ih k (by omega)]
      simp [Nat.even_add]

lemma fract_shift (x e : ℝ) (h0 : 0 ≤ Int.fract x + e) (h1 : Int.fract x + e < 1) :
    Int.fract (x + e) = Int.fract x + e := by
  rw [Int.fract_eq_iff]
  refine ⟨h0, h1, ⌊x⌋, ?_⟩
  rw [← Int.self_sub_floor]; ring

lemma abs_conj_lt : |ψ| < 1 := by
  rw [abs_lt]; constructor
  · exact neg_one_lt_goldenConj
  · linarith [goldenConj_neg]

lemma exists_small (δ : ℝ) (hδ : 0 < δ) (j : ℕ) : ∃ t : ℕ, |ψ| ^ (6 * t + j) < δ := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ abs_conj_lt
  refine ⟨N, lt_of_le_of_lt ?_ hN⟩
  exact pow_le_pow_of_le_one (abs_nonneg _) abs_conj_lt.le (by omega)

lemma stable (n : ℕ) : ∃ δ > 0, ∀ e : ℝ, 0 ≤ e → e < δ → ∀ i < n,
    let y := ((2 * i + 1 : ℕ) : ℝ) * φ
    B y = B (y+e) := by
  induction n with
  | zero => exact ⟨1,one_pos,by simp⟩
  | succ n ih =>
    obtain ⟨d,hd,H⟩ := ih
    let x := ((2 * n + 1 : ℕ) : ℝ)*φ
    have hx := Int.fract_lt_one x
    have hy := Int.fract_nonneg x
    have h : ∃ c > 0, ∀ e, 0 ≤ e → e < c → B x = B (x+e) := by
      have := one_lt_goldenRatio
      by_cases q : 2 - φ ≤ Int.fract x
      · refine ⟨1-Int.fract x,by linarith, fun e he he' => ?_⟩
        simp [B,fract_shift _ _ (by linarith) (by linarith),q,show 2-φ ≤ Int.fract x+e by linarith]
      · refine ⟨2-φ-Int.fract x,by linarith, fun e he he' => ?_⟩
        simp [B,fract_shift _ _ (by linarith) (by linarith),q,show ¬2-φ ≤ Int.fract x+e by linarith]
    obtain ⟨c,hc,h⟩ := h
    refine ⟨min d c,lt_min hd hc,fun e he he' i hi => ?_⟩
    rw [lt_min_iff] at he'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact H _ he he'.1 i hi
    · exact h _ he he'.2

lemma occurs (n : ℕ) : ∃ k : ℕ, 1 ≤ k ∧ ∀ i < n, v i = u (k-1+i) := by
  obtain ⟨δ,hδ,H⟩ := stable n
  obtain ⟨t,ht⟩ := exists_small δ hδ 1
  let m := 6*t+1
  have hf : ¬Even (Nat.fib m) := by rw [fib_even_iff]; unfold m; omega
  obtain ⟨q,hq⟩ := Nat.not_even_iff_odd.mp hf
  have hn : ψ^m < 0 := Odd.pow_neg (show Odd m from ⟨3*t, by unfold m; omega⟩) goldenConj_neg
  refine ⟨q+2,by omega,fun i hi => ?_⟩
  rw [U,V,show 2*(q+2-1+i) = Nat.fib m + (2*i + 1) by omega]
  conv_rhs => rw [Nat.cast_add, add_mul, shift]
  exact H _ (by linarith) (by rw [←abs_of_neg hn, abs_pow];exact ht) _ hi

lemma fail (k : ℕ) : ∃ i, v i ≠ u (k+i) := by
  let z : ℤ := 2 * k - 1
  let x : ℝ := z*φ
  let y := Int.fract x
  have hy : 0 < y := by
    refine lt_of_le_of_ne (Int.fract_nonneg _) ?_
    intro q
    apply (goldenRatio_irrational.intCast_mul (show z ≠ 0 by unfold z; omega)).ne_int ⌊x⌋
    change x = _
    change 0 = Int.fract x at q
    rw [←Int.self_sub_floor] at q
    linarith
  have hy' : y < 1 := Int.fract_lt_one x
  have h1 := one_lt_goldenRatio
  have h2 := goldenRatio_lt_two
  have hit (m : ℕ) (h : ¬Even (Nat.fib m))
      (hb : B (-ψ^m) ≠ B (x + -ψ^m)) : ∃ i, v i ≠ u (k+i) := by
    obtain ⟨i,hi⟩ := Nat.not_even_iff_odd.mp h
    have e : 2*i + 1 = Nat.fib m := by omega
    have w : ((2*(k+i) : ℕ):ℝ)*φ = Nat.fib m*φ+x := by
      rw [←e]; unfold x z; push_cast; ring
    refine ⟨i,?_⟩
    rw [U,V,e,w,shift m x,←add_zero ((Nat.fib m:ℝ)*φ),shift,zero_add]
    exact hb
  by_cases q : 2-φ ≤ y
  · obtain ⟨t,ht⟩ := exists_small (min (2-φ) (1-y)) (lt_min (by linarith) (by linarith)) 1
    let m := 6*t+1
    apply hit m (by rw [fib_even_iff];unfold m;omega)
    have hn : ψ^m < 0 := Odd.pow_neg (show Odd m from ⟨3*t+0,by unfold m;omega⟩) goldenConj_neg
    change |ψ|^m < _ at ht
    rw [←abs_pow,abs_of_neg hn,lt_min_iff] at ht
    unfold B
    rw [fract_shift x _ (by change 0 ≤ y + _;linarith) (by change y + _ < 1;linarith),
      Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩,if_neg (by linarith),
      if_pos (by change 2-φ ≤ y + _;linarith)]
    decide
  · obtain ⟨t,ht⟩ := exists_small (min y (φ-1)) (lt_min hy (by linarith)) 2
    let m := 6*t+2
    apply hit m (by rw [fib_even_iff];unfold m;omega)
    have hp : 0 < ψ^m := Even.pow_pos (show Even m from ⟨3*t+1,by unfold m;omega⟩) goldenConj_ne_zero
    change |ψ|^m < _ at ht
    rw [←abs_pow,abs_of_pos hp,lt_min_iff] at ht
    have he : Int.fract (-ψ^m) = 1-ψ^m :=
      Int.fract_eq_iff.mpr ⟨by linarith,by linarith,-1,by push_cast;ring⟩
    unfold B
    rw [he,fract_shift x _ (by change 0 ≤ y + _;linarith) (by change y + _ < 1;linarith),
      if_pos (by linarith),if_neg (by change ¬2-φ ≤ y + _;linarith)]
    decide

theorem OMA.solution : type_of% @OMA.S_oeis_a339054.main := by
  apply Set.infinite_of_forall_exists_gt
  intro K
  choose d hd using fail
  let n := (Finset.range K).sup d + 1
  have hn : 1 ≤ a n ∧ ∀ i < n, v i = u (a n-1+i) :=
    Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ ∀ i < n, v i = u (k-1+i)}) (occurs n)
  refine ⟨a n, ⟨n, Nat.succ_pos _,rfl⟩,?_⟩
  by_contra! h
  exact hd _ (hn.2 _ (Nat.lt_succ_of_le (Finset.le_sup (f := d) (Finset.mem_range.mpr (by omega)))))
