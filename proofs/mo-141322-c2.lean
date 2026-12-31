import OMAStatements.S_mo_141322_c2

section
open OMA.S_mo_141322_c2 Real Set

abbrev Eig (n : ℕ) (a x : ℝ) : Prop := Module.End.HasEigenvalue (Matrix.toLin' (A n a)) x

lemma eigF (n : ℕ) (a φ c : ℝ) (f : ℝ → ℝ) (hn : 2 ≤ n) (h0 : f 0 = 0) (h1 : f φ ≠ 0)
    (hr : ∀ x, f (x + φ) + f (x - φ) = 2 * c * f x)
    (hb : a ^ 2 * f ((n + 1) * φ) = (1 - a ^ 2) * f ((n - 1) * φ)) :
    Eig n a (2 * a ^ 2 * c) ∧ Eig n a (-(2 * a ^ 2 * c)) := by
  suffices h : ∀ s : ℝ, s ^ 2 = 1 → Eig n a (s * (2 * a ^ 2 * c)) from
    ⟨by simpa using h 1 (one_pow 2), by simpa using h (-1) neg_one_sq⟩
  intro s hs
  let w : ℕ → ℝ := fun i => if i = 0 then a else a ^ 2
  let v : ℕ → ℝ := fun i => s ^ i * (if i = 0 then a else 1) * f ((n - i) * φ)
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun i : Fin n => v i)
    ⟨Module.End.mem_eigenspace_iff.2 (funext fun ⟨i, hi⟩ => ?_), fun h => h1 ?_⟩
  · let F : ℕ → ℝ := fun j => (if i + 1 = j then w i else if j + 1 = i then w j else 0) * v j
    change ∑ j : Fin n, F j = s * (2 * a ^ 2 * c) * v i
    rw [← Finset.sum_range F, Finset.sum_eq_add (i - 1) (i + 1) (by omega)
      (fun j _ h => by simp only [F]; rw [if_neg (by omega), if_neg (by omega), zero_mul])
      (fun h => absurd (Finset.mem_range.2 (by omega)) h)
      (fun h => by simp [F, v, show n = i + 1 by simp at h; omega, h0])]
    rcases i with _ | k
    · have e := hr (n * φ)
      rw [← add_one_mul, ← sub_one_mul] at e
      simp [F, w, v]
      linear_combination (a * s) * (a ^ 2 * e - hb)
    · have e := hr ((n - (k + 1)) * φ)
      simp [F, w, v]
      split_ifs <;> first | omega | linear_combination (norm := ring_nf) a ^ 2 * s ^ (k + 2) * e - a ^ 2 * s ^ k * f ((n - k) * φ) * hs
  · have := congrFun h ⟨n - 1, by omega⟩
    simpa [v, show s ≠ 0 by rintro rfl; simp at hs, show n - 1 ≠ 0 by omega, show 1 ≤ n by omega, Nat.cast_sub] using this

lemma eigTrig (n : ℕ) (a φ : ℝ) (hn : 2 ≤ n) (h : φ ∈ Ioo 0 π) (he : TrigEq n a φ) :
    Eig n a (2 * a ^ 2 * cos φ) ∧ Eig n a (-(2 * a ^ 2 * cos φ)) :=
  eigF n a φ _ sin hn sin_zero (sin_pos_of_pos_of_lt_pi h.1 h.2).ne' (fun x => by rw [sin_add, sin_sub]; ring) he

lemma countE (n : ℕ) (a : ℝ) (lam : ℕ → ℝ) (hl : StrictAntiOn lam (Icc 1 n))
    (he : ∀ k ∈ Icc 1 n, Eig n a (lam k)) : {x | Eig n a x} = lam '' Icc 1 n := by
  refine Subset.antisymm (fun x hx => by_contra fun h => ?_) (image_subset_iff.2 he)
  refine (A n a).charpoly_monic.ne_zero (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
    (insert x ((Finset.Icc 1 n).image lam)) (fun y hy => ?_) ?_)
  · have : Eig n a y := by
      obtain rfl | hy := Finset.mem_insert.1 hy
      · exact hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
      exact he k (by simpa using hk)
    rwa [Eig, Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin'] at this
  · rw [Finset.card_insert_of_notMem (by simpa using h),
      Finset.card_image_of_injOn (by simpa using hl.injOn), Matrix.charpoly_natDegree_eq_dim]
    simp

lemma grid (n : ℕ) (a : ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    0 < (-1) ^ k * (a ^ 2 * sin ((n + 1) * (k * π / n)) - (1 - a ^ 2) * sin ((n - 1) * (k * π / n))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have : 0 < sin (k * π / n) := by
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hn0, mul_comm π]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.2 hkn) pi_pos
  rw [add_mul, sub_mul (n : ℝ), mul_div_cancel₀ _ hn0.ne', one_mul, add_comm, sin_add_nat_mul_pi, sin_nat_mul_pi_sub]
  rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> linarith

lemma exMidT (n : ℕ) (a : ℝ) (k : ℕ) (hk : 1 < k) (hkn : k < n) :
    ∃ θ ∈ Ioo (((k : ℝ) - 1) * π / n) ((k : ℝ) * π / n), TrigEq n a θ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := grid n a (j + 1) (by omega) hkn
  rw [pow_succ, mul_neg_one, neg_mul, neg_pos] at h
  obtain ⟨x, hx, hf⟩ := intermediate_value_Ioo' (show (j : ℕ) * π / n ≤ (j + 1 : ℕ) * π / n by gcongr; simp)
    (f := fun θ => (-1) ^ j * (a ^ 2 * sin ((n + 1) * θ) - (1 - a ^ 2) * sin ((n - 1) * θ)))
    (by fun_prop) (show (0 : ℝ) ∈ Ioo _ _ from ⟨h, grid n a j (by omega) (by omega)⟩)
  exact ⟨x, by simpa using hx, sub_eq_zero.1 ((mul_eq_zero.1 hf).resolve_left (pow_ne_zero _ (by norm_num)))⟩

lemma nearR (n : ℕ) (a s b : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hd : ∀ k : ℝ, HasDerivAt (fun x => f (k * x)) k 0) (h0 : f 0 = 0)
    (hs : 0 < s * (2 * n * a ^ 2 - (n - 1))) (hb : 0 < b)
    (hfb : s * (a ^ 2 * f ((n + 1) * b) - (1 - a ^ 2) * f ((n - 1) * b)) < 0) :
    ∃ x, 0 < x ∧ x < b ∧ a ^ 2 * f ((n + 1) * x) = (1 - a ^ 2) * f ((n - 1) * x) := by
  obtain ⟨x, hx, hxb⟩ := (((((hd (n + 1)).const_mul (a ^ 2)).sub ((hd (n - 1)).const_mul (1 - a ^ 2))).const_mul
    s).tendsto_slope_zero_right.eventually (lt_mem_nhds
      (show 0 < s * (a ^ 2 * (n + 1) - (1 - a ^ 2) * (n - 1)) by convert hs using 1; ring))
    |>.and (Ioo_mem_nhdsGT hb)).exists
  simp [h0] at hx
  obtain ⟨y, hy, he⟩ := intermediate_value_Ioo' hxb.2.le
    (f := fun x => s * (a ^ 2 * f ((n + 1) * x) - (1 - a ^ 2) * f ((n - 1) * x))) (by fun_prop)
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨hfb, (mul_pos_iff_of_pos_left (inv_pos.2 hxb.1)).1 hx⟩)
  exact ⟨y, hxb.1.trans hy.1, hy.2, sub_eq_zero.1 ((mul_eq_zero.1 he).resolve_left (left_ne_zero_of_mul hs.ne'))⟩

lemma topE (n : ℕ) (a : ℝ) (hn : 2 ≤ n) (ha : a ≠ 0) :
    ∃ c, cos (π / n) < c ∧ (Eig n a (2 * a ^ 2 * c) ∧ Eig n a (-(2 * a ^ 2 * c))) ∧
      ((n : ℝ) - 1 < 2 * n * a ^ 2 → ∃ θ ∈ Ioo 0 (π / n), TrigEq n a θ ∧ c = cos θ) ∧
      (2 * n * a ^ 2 = (n : ℝ) - 1 → c = 1) ∧
      (2 * n * a ^ 2 < (n : ℝ) - 1 → ∃ t, 0 < t ∧ HypEq n a t ∧ c = cosh t) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpn : 0 < π / n := by positivity
  have hpn1 : π / n < π := by rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have hc1 : cos (π / n) < 1 := by simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hpn1.le hpn
  rcases lt_trichotomy ((n : ℝ) - 1) (2 * n * a ^ 2) with h | h | h
  · obtain ⟨θ, h1, h2, he⟩ := nearR n a 1 (π / n) sin continuous_sin
      (fun k => by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).sin) sin_zero (by linarith) hpn
      (by have := grid n a 1 le_rfl (by omega); simp at this ⊢; linarith)
    exact ⟨_, cos_lt_cos_of_nonneg_of_le_pi h1.le hpn1.le h2, eigTrig n a θ hn ⟨h1, h2.trans hpn1⟩ he,
      fun _ => ⟨θ, ⟨h1, h2⟩, he, rfl⟩, fun _ => by linarith, fun _ => by linarith⟩
  · exact ⟨1, hc1, eigF n a 1 1 id hn rfl one_ne_zero (fun x => by simp only [id]; ring)
      (by simp only [id]; linear_combination -h), fun _ => by linarith, fun _ => rfl, fun _ => by linarith⟩
  · obtain ⟨t, ht0, hat⟩ : ∃ t : ℝ, 0 < t ∧ a ^ 2 * t = 1 := ⟨1 / a ^ 2, by positivity, by field_simp⟩
    have h5 : a ^ 2 * t ≤ a ^ 2 * cosh t :=
      mul_le_mul_of_nonneg_left ((self_le_sinh_iff.2 ht0.le).trans (sinh_lt_cosh t).le) (sq_nonneg a)
    rw [hat] at h5
    have e : a ^ 2 * sinh ((n + 1) * t) + a ^ 2 * sinh ((n - 1) * t) = 2 * sinh (n * t) * (a ^ 2 * cosh t) := by
      rw [add_one_mul, sub_one_mul, sinh_add, sinh_sub]; ring
    have h6 : sinh ((n - 1) * t) ≤ sinh (n * t) := sinh_le_sinh.2 (by nlinarith)
    have h7 : 0 < sinh ((n - 1) * t) := sinh_pos_iff.2 (mul_pos (by linarith) ht0)
    have := le_mul_of_one_le_right (h7.le.trans h6) h5
    obtain ⟨y, hy1, -, he⟩ := nearR n a (-1) t sinh continuous_sinh
      (fun k => by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).sinh) sinh_zero (by linarith) ht0 (by linarith)
    exact ⟨_, hc1.trans (one_lt_cosh.2 hy1.ne'), eigF n a y _ sinh hn sinh_zero (sinh_pos_iff.2 hy1).ne'
        (fun x => by rw [sinh_add, sinh_sub]; ring) he,
      fun _ => by linarith, fun _ => by linarith, fun _ => ⟨y, hy1, he, rfl⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_141322_c2.main := by
  intro n a hn ha
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha2 : 0 < 2 * a ^ 2 := by positivity
  obtain ⟨d, hd, hE, hc1, hc2, hc3⟩ := topE n a hn ha
  choose! θ hθ he using fun k (h1 : 1 < k) (h2 : k < n) => exMidT n a k h1 h2
  let g : ℕ → ℝ := fun k => 2 * a ^ 2 * cos (k * π / n)
  let lam : ℕ → ℝ := fun k => if k = 1 then 2 * a ^ 2 * d else if k = n then -(2 * a ^ 2 * d)
    else 2 * a ^ 2 * cos (θ k)
  have l1 : lam 1 = 2 * a ^ 2 * d := rfl
  have ln : lam n = -(2 * a ^ 2 * d) := by simp [lam, show n ≠ 1 by omega]
  have lk : ∀ k, 1 < k → k < n → lam k = 2 * a ^ 2 * cos (θ k) := fun k h1 h2 => by
    simp [lam, h1.ne', h2.ne]
  have arg : ∀ k : ℕ, k ≤ n → (k : ℝ) * π / n ∈ Icc 0 π := fun k hk =>
    ⟨by positivity, by rw [div_le_iff₀ hn0, mul_comm π]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) pi_pos.le⟩
  have mono : ∀ x y : ℝ, 0 ≤ x → y ≤ π → x < y → 2 * a ^ 2 * cos y < 2 * a ^ 2 * cos x :=
    fun x y h1 h2 h3 => mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi h1 h2 h3) ha2
  have hg : ∀ i j : ℕ, i ≤ j → j ≤ n → g j ≤ g i := fun i j hij hj =>
    mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi (arg i (hij.trans hj)).1 (arg j hj).2
      (by gcongr)) ha2.le
  have cell : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ φ ∈ Ioo (((k : ℝ) - 1) * π / n) ((k : ℝ) * π / n),
      φ ∈ Ioo 0 π ∧ g k < 2 * a ^ 2 * cos φ ∧ 2 * a ^ 2 * cos φ < g (k - 1) := by
    intro k hk hkn φ hφ
    have h1 := arg k hkn
    have h2 := arg (k - 1) (by omega)
    simp only [g]
    rw [Nat.cast_sub hk, Nat.cast_one] at h2 ⊢
    have h3 := h2.1.trans_lt hφ.1
    have h4 := hφ.2.trans_le h1.2
    exact ⟨⟨h3, h4⟩, mono _ _ h3.le h1.2 hφ.2, mono _ _ h2.1 h4.le hφ.1⟩
  have H1 : ∀ j, 1 ≤ j → j < n → g j < lam j := by
    intro j h1 h2
    rcases h1.eq_or_lt with rfl | h1
    · exact mul_lt_mul_of_pos_left (by simpa using hd) ha2
    · rw [lk j h1 h2]; exact (cell j h1.le h2.le _ (hθ j h1 h2)).2.1
  have gn : g (n - 1) = -g 1 := by
    simp only [g]
    rw [← mul_neg, ← cos_pi_sub, Nat.cast_sub (by omega), sub_mul, sub_div, mul_div_cancel_left₀ _ hn0.ne']
  have H2 : ∀ j, 1 < j → j ≤ n → lam j < g (j - 1) := by
    intro j h1 h2
    rcases h2.eq_or_lt with h | h2
    · rw [h, ln, gn]; exact neg_lt_neg (H1 1 le_rfl (by omega))
    · rw [lk j h1 h2]; exact (cell j h1.le h2.le _ (hθ j h1 h2)).2.2
  have hanti : StrictAntiOn lam (Icc 1 n) := fun i hi j hj hij =>
    ((H2 j (hi.1.trans_lt hij) hj.2).trans_le (hg i (j - 1) (by omega) (by have := hj.2; omega))).trans
      (H1 i hi.1 (hij.trans_le hj.2))
  have heig : ∀ k ∈ Icc 1 n, Eig n a (lam k) := by
    intro k hk
    rcases hk.1.eq_or_lt with h | h1
    · rw [← h, l1]; exact hE.1
    rcases hk.2.eq_or_lt with h | h2
    · rw [h, ln]; exact hE.2
    rw [lk k h1 h2]
    exact (eigTrig n a _ hn (cell k h1.le h2.le _ (hθ k h1 h2)).1 (he k h1 h2)).1
  have hset := countE n a lam hanti heig
  have uniq : ∀ k, 1 ≤ k → k < n → ∀ x, Eig n a x → g k < x → (1 < k → x < g (k - 1)) → x = lam k := by
    intro k h1 h2 x hx h3 h4
    obtain ⟨j, hj, rfl⟩ : x ∈ lam '' Icc 1 n := hset ▸ hx
    rcases lt_trichotomy j k with h | h | h
    · have := H1 j hj.1 (h.trans h2)
      have := hg j (k - 1) (by omega) (by omega)
      have := h4 (hj.1.trans_lt h)
      linarith
    · rw [h]
    · have := H2 j (h1.trans_lt h) hj.2
      have := hg k (j - 1) (by omega) (by have := hj.2; omega)
      linarith
  have htv : ∀ k, 1 ≤ k → k < n → ∀ ψ ∈ Ioo (((k : ℝ) - 1) * π / n) ((k : ℝ) * π / n),
      TrigEq n a ψ → IsTrigValue n a k (lam k) := by
    intro k h1 h2 ψ hψ hψe
    have key : ∀ φ ∈ Ioo (((k : ℝ) - 1) * π / n) ((k : ℝ) * π / n), TrigEq n a φ → 2 * a ^ 2 * cos φ = lam k := by
      intro φ hφ h
      obtain ⟨h4, h5, h6⟩ := cell k h1 h2.le φ hφ
      exact uniq k h1 h2 _ (eigTrig n a φ hn h4 h).1 h5 fun _ => h6
    refine ⟨ψ, hψ, fun φ hφ => ⟨fun h => ?_, fun h => h ▸ hψe⟩, (key ψ hψ hψe).symm⟩
    exact injOn_cos (Ioo_subset_Icc_self (cell k h1 h2.le φ hφ).1) (Ioo_subset_Icc_self (cell k h1 h2.le ψ hψ).1)
      (mul_left_cancel₀ ha2.ne' ((key φ hφ h).trans (key ψ hψ hψe).symm))
  refine ⟨lam, hanti, hset, fun k h1 h2 => htv k h1.le h2 _ (hθ k h1 h2) (he k h1 h2), by rw [ln, l1],
    fun h => ?_, fun h => by rw [l1, hc2 h, mul_one], fun h => ?_⟩
  · obtain ⟨ψ, hψ, hψe, -⟩ := hc1 h
    exact htv 1 le_rfl (by omega) ψ (by simpa using hψ) hψe
  · obtain ⟨t, ht, hte, rfl⟩ := hc3 h
    refine ⟨t, ht, fun s hs => ⟨fun h' => ?_, fun h' => h' ▸ hte⟩, l1⟩
    have := uniq 1 le_rfl (by omega) _ (eigF n a s _ sinh hn sinh_zero (sinh_pos_iff.2 hs).ne'
      (fun x => by rw [sinh_add, sinh_sub]; ring) h').1
      (mul_lt_mul_of_pos_left ((cos_le_one _).trans_lt (one_lt_cosh.2 hs.ne')) ha2) (by simp)
    exact cosh_strictMonoOn.injOn hs.le ht.le (mul_left_cancel₀ ha2.ne' (this.trans l1))

end
