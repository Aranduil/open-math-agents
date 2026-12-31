import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1

/-! Kernel checks for the finite Lonely Runner interval certificates. -/

namespace RunnerProof

private abbrev Arc := ℕ × ℕ × ℕ

private theorem overlap_eq (L U s c : ℕ) (hLU : L ≤ U) :
    min U (s + c) - max L s = min c (U - s) - min c (L - s) := by
  omega

private theorem sum_sub {α : Type} (xs : List α) (f g : α → ℕ)
    (h : ∀ x, g x ≤ f x) :
    (xs.map fun x => f x - g x).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hsum := List.sum_le_sum (l := xs) (fun x _ => h x)
    simp only [List.map_cons, List.sum_cons, ih]
    have hx := h x
    omega

/-- Total length covered before `x` by bands of width `c` starting at multiples of `d`. -/
private def bandPrefix (x d c : ℕ) : ℕ := x / d * c + min c (x % d)

private theorem sum_clamps (x d c start len : ℕ) (hd : 0 < d) (hc : c ≤ d)
    (hstart : start ≤ x / d) (hend : x / d < start + len) :
    ((List.range' start len).map fun k => min c (x - d * k)).sum =
      bandPrefix x d c - start * c := by
  let k := x / d
  have hx : d * k + x % d = x := Nat.div_add_mod x d
  have hm := Nat.mod_lt x hd
  change start ≤ k at hstart
  change k < start + len at hend
  have hsplit : List.range' start len =
      List.range' start (k - start) ++ k :: List.range' (k + 1) (start + len - (k + 1)) := by
    have h := @List.range'_append start (k - start + 1) (start + len - (k + 1)) 1
    simp only [Nat.one_mul, List.range'_1_concat] at h
    rw [show start + (k - start) = k by omega,
      show start + (k - start + 1) = k + 1 by omega,
      show k - start + 1 + (start + len - (k + 1)) = len by omega] at h
    simpa using h.symm
  have hfull : (List.range' start (k - start)).map (fun j => min c (x - d * j)) =
      (List.range' start (k - start)).map (fun _ => c) := by
    apply List.map_congr_left
    intro j hj
    have hjk : j + 1 ≤ k := by
      have := List.mem_range'_1.mp hj
      omega
    have h := Nat.mul_le_mul_left d hjk
    rw [Nat.mul_add, Nat.mul_one] at h
    exact min_eq_left (by omega)
  have hzero : (List.range' (k + 1) (start + len - (k + 1))).map
      (fun j => min c (x - d * j)) =
      (List.range' (k + 1) (start + len - (k + 1))).map (fun _ => 0) := by
    apply List.map_congr_left
    intro j hj
    have h := Nat.mul_le_mul_left d (List.mem_range'_1.mp hj).1
    rw [Nat.mul_add, Nat.mul_one] at h
    simp [show x - d * j = 0 by omega]
  have hmul : (k - start) * c + start * c = k * c := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hstart]
  rw [hsplit, List.map_append, List.sum_append, hfull, List.map_cons, List.sum_cons, hzero]
  simp [bandPrefix, ← show k = x / d from rfl, show x - d * k = x % d by omega, ← hmul]
  omega

private def arcMass (Q w A B : ℕ) : ℕ :=
  bandPrefix (19 * w * B + Q) (19 * Q) (2 * Q) -
    bandPrefix (19 * w * A + Q) (19 * Q) (2 * Q)

private theorem arcMass_eq (Q w A B : ℕ) (hQ : 0 < Q) (hAB : A ≤ B) :
    ((List.range' (w * A / Q) (w * B / Q + 2 - w * A / Q)).map fun k =>
      min (19 * w * B + Q) ((19 * k + 2) * Q) -
        max (19 * w * A + Q) (19 * k * Q)).sum = arcMass Q w A B := by
  let start := w * A / Q
  let stop := w * B / Q + 2
  have hABw := Nat.mul_le_mul_left w hAB
  have hstarts : start ≤ stop := by
    have h := Nat.div_le_div_right (c := Q) hABw
    dsimp [start, stop]
    omega
  have hmul : 19 * Q * start ≤ 19 * (w * A) := by
    simpa [start, Nat.mul_assoc] using Nat.mul_le_mul_left 19 (Nat.mul_div_le (w * A) Q)
  have hleft (x : ℕ) (hx : w * A ≤ x) : start ≤ (19 * x + Q) / (19 * Q) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 19 * Q)).2
    rw [Nat.mul_comm start]
    omega
  have hright (x : ℕ) (hx : x ≤ w * B) : (19 * x + Q) / (19 * Q) < start + (stop - start) := by
    rw [Nat.add_sub_of_le hstarts]
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 19 * Q)).2
    have h := Nat.lt_mul_div_succ (w * B) hQ
    calc
      19 * x + Q < 19 * (Q * (w * B / Q + 1)) + 19 * Q := by omega
      _ = stop * (19 * Q) := by dsimp [stop]; ring
  let L := 19 * (w * A) + Q
  let U := 19 * (w * B) + Q
  let d := 19 * Q
  let c := 2 * Q
  have hLU : L ≤ U := by dsimp [L, U]; omega
  change ((List.range' start (stop - start)).map _).sum = arcMass Q w A B
  have hmap : (List.range' start (stop - start)).map (fun k =>
      min (19 * w * B + Q) ((19 * k + 2) * Q) - max (19 * w * A + Q) (19 * k * Q)) =
      (List.range' start (stop - start)).map (fun k => min c (U - d * k) - min c (L - d * k)) := by
    apply List.map_congr_left
    intro k _
    have hs : (19 * k + 2) * Q = d * k + c := by dsimp [d, c]; ring
    have ht : 19 * k * Q = d * k := by dsimp [d]; ring
    simpa only [hs, ht, L, U, Nat.mul_assoc] using overlap_eq L U (d * k) c hLU
  rw [hmap, sum_sub _ _ _ (fun _ => min_le_min (le_refl c) (Nat.sub_le_sub_right hLU _)),
    sum_clamps U d c start (stop - start) (by dsimp [d]; omega) (by dsimp [d, c]; omega)
      (hleft _ hABw) (hright _ le_rfl),
    sum_clamps L d c start (stop - start) (by dsimp [d]; omega) (by dsimp [d, c]; omega)
      (hleft _ le_rfl) (hright _ hABw)]
  have hbase : start * c ≤ bandPrefix L d c := by
    have h := Nat.mul_le_mul_right c (hleft (w * A) le_rfl)
    dsimp [bandPrefix, L, d]
    omega
  simp only [arcMass, L, U, d, c, Nat.mul_assoc] at *
  omega

private def totalMass (P : List Arc) : ℕ :=
  (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum

private def windowMass (Q w : ℕ) (P : List Arc) : ℕ :=
  P.foldl (fun acc p => acc + p.2.2 * arcMass Q w p.1 p.2.1) 0

private def windowBound (Q n d : ℕ) (P : List Arc) (T w : ℕ) : Prop :=
  d * windowMass Q w P ≤ n * (19 * w * T)

private theorem bandPrefix_shift (d c k z : ℕ) (hd : 0 < d) :
    bandPrefix (d * k + z) d c = k * c + bandPrefix z d c := by
  simp only [bandPrefix, Nat.mul_add_div hd, Nat.mul_add_mod, Nat.add_mul, Nat.add_assoc]

private def minNat (a b : ℕ) : ℕ := bif a.ble b then a else b

private theorem minNat_eq (a b : ℕ) : minNat a b = min a b := by
  cases h : a.ble b
  · have hle : b ≤ a := by
      by_contra! hlt
      simp [Nat.ble_eq_true_of_le hlt.le] at h
    simp [minNat, h, min_eq_right hle]
  · simp [minNat, h, min_eq_left (Nat.ble_eq.mp h)]

/-- The opening partial band and any subsequent bands, measured from the starting phase. -/
private def segmentMass (period width phase gap : ℕ) : ℕ :=
  let head := minNat gap (Nat.sub width phase)
  let untilNext := Nat.sub period phase
  bif gap.ble untilNext then head else
    let rest := Nat.sub gap untilNext
    Nat.add head (bif rest.blt period then minNat width rest else bandPrefix rest period width)

private theorem segmentMass_eq (d c r g : ℕ) (hd : 0 < d) (hc : c ≤ d) (hr : r < d) :
    segmentMass d c r g = bandPrefix (r + g) d c - min c r := by
  unfold segmentMass
  change (bif g.ble (d - r) then minNat g (c - r) else
    minNat g (c - r) + (bif (g - (d - r)).blt d then minNat c (g - (d - r))
      else bandPrefix (g - (d - r)) d c)) = _
  simp only [minNat_eq]
  have hrest : (bif (g - (d - r)).blt d then min c (g - (d - r))
      else bandPrefix (g - (d - r)) d c) = bandPrefix (g - (d - r)) d c := by
    cases h : (g - (d - r)).blt d
    · rfl
    · have h := Nat.blt_eq.mp h
      simp [bandPrefix, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  rw [hrest]
  suffices h : min g (c - r) + bandPrefix (g - (d - r)) d c = bandPrefix (r + g) d c - min c r by
    cases hgap : g.ble (d - r)
    · exact h
    · have hz : g - (d - r) = 0 := Nat.sub_eq_zero_of_le (Nat.ble_eq.mp hgap)
      simpa [hz, bandPrefix] using h
  by_cases h : r + g < d
  · simp only [show g - (d - r) = 0 by omega, bandPrefix,
      Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.zero_div, Nat.zero_mod, Nat.zero_mul,
      Nat.zero_add, min_zero, Nat.add_zero]
    omega
  · rw [show r + g = d * 1 + (g - (d - r)) by omega, bandPrefix_shift d c 1 _ hd, Nat.one_mul]
    have hx : min g (c - r) = c - min c r := by omega
    omega

private theorem bandPrefix_mono (d c : ℕ) : Monotone (fun x => bandPrefix x d c) := by
  intro a b hab
  change bandPrefix a d c ≤ bandPrefix b d c
  have hq := Nat.div_le_div_right (c := d) hab
  by_cases heq : a / d = b / d
  · have ha := Nat.div_add_mod a d
    have hb := Nat.div_add_mod b d
    rw [heq] at ha
    unfold bandPrefix
    rw [heq]
    omega
  · have hmul := Nat.mul_le_mul_right c (show a / d + 1 ≤ b / d by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    unfold bandPrefix
    omega

private theorem segmentMass_eq_arcMass (Q w a b : ℕ) :
    segmentMass (19 * Q) (2 * Q) ((19 * w * a + Q) % (19 * Q)) (19 * w * (b - a)) =
      arcMass Q w a b := by
  by_cases hQ : Q = 0
  · subst Q
    simp [segmentMass, minNat_eq, arcMass, bandPrefix]
  let d := 19 * Q
  let c := 2 * Q
  let x := 19 * w * a + Q
  let y := 19 * w * b + Q
  have hd : 0 < d := by dsimp [d]; omega
  have hc : c ≤ d := by dsimp [c, d]; omega
  change segmentMass d c (x % d) (19 * w * (b - a)) = bandPrefix y d c - bandPrefix x d c
  rw [segmentMass_eq d c _ _ hd hc (Nat.mod_lt x hd), Nat.mul_sub_left_distrib]
  have hxy : 19 * w * b - 19 * w * a = y - x := by dsimp [x, y]; omega
  rw [hxy]
  have hx : bandPrefix x d c = x / d * c + min c (x % d) := rfl
  by_cases hab : x ≤ y
  · have hy : y = d * (x / d) + (x % d + (y - x)) := by
      have h := Nat.div_add_mod x d
      omega
    conv_rhs => rw [hy, bandPrefix_shift d c _ _ hd, hx]
    omega
  · rw [show y - x = 0 by omega, Nat.add_zero]
    have h₁ : bandPrefix (x % d) d c = min c (x % d) := by
      simp [bandPrefix, Nat.div_eq_of_lt (Nat.mod_lt x hd), Nat.mod_eq_of_lt (Nat.mod_lt x hd)]
    rw [h₁, Nat.sub_self, Nat.sub_eq_zero_of_le (bandPrefix_mono d c (show y ≤ x by omega))]

private def fastWindowMass (Q w : ℕ) (P : List Arc) : ℕ :=
  let multiplier := Nat.mul 19 w
  let period := Nat.mul 19 Q
  let width := Nat.mul 2 Q
  P.foldl (fun acc p => Nat.add acc (Nat.mul p.2.2 (segmentMass period width
    (Nat.mod (Nat.add (Nat.mul multiplier p.1) Q) period) (Nat.mul multiplier (Nat.sub p.2.1 p.1))))) 0

private theorem fastWindowMass_eq (Q w : ℕ) (P : List Arc) :
    fastWindowMass Q w P = windowMass Q w P := by
  unfold fastWindowMass windowMass
  change P.foldl (fun acc p => acc + p.2.2 * segmentMass (19 * Q) (2 * Q)
    ((19 * w * p.1 + Q) % (19 * Q)) (19 * w * (p.2.1 - p.1))) 0 = _
  simp only [segmentMass_eq_arcMass]

private def checkSpan (Q n d : ℕ) (P : List Arc) (T start len : ℕ) : Bool :=
  (List.range' start len).all fun w =>
    (Nat.mul d (fastWindowMass Q w P)).ble (Nat.mul n (Nat.mul (Nat.mul 19 w) T))

private theorem spanChecked {Q n d : ℕ} {P : List Arc} {T start len : ℕ}
    (h : checkSpan Q n d P T start len = true) :
    ∀ w ∈ List.range' start len, windowBound Q n d P T w := by
  intro w hw
  have bound := List.all_eq_true.mp h w hw
  change (d * fastWindowMass Q w P).ble (n * (19 * w * T)) = true at bound
  rw [fastWindowMass_eq] at bound
  exact Eq.mp Nat.ble_eq bound

private def checkBlocks (Q n d : ℕ) (P : List Arc) (T start len : ℕ) : Bool :=
  (List.range ((len + 31) / 32)).all fun block =>
    checkSpan Q n d P T (start + 32 * block) (min 32 (len - 32 * block))

private theorem blocksChecked {Q n d : ℕ} {P : List Arc} {T start len : ℕ}
    (h : checkBlocks Q n d P T start len = true) :
    ∀ w ∈ List.range' start len, windowBound Q n d P T w := by
  intro w hw
  rw [List.mem_range'_1] at hw
  let block := (w - start) / 32
  have hblock : block < (len + 31) / 32 := by
    dsimp [block]
    omega
  have checked := List.all_eq_true.mp h block (List.mem_range.mpr hblock)
  apply spanChecked checked
  rw [List.mem_range'_1]
  dsimp [block]
  omega

private theorem bandPrefix_envelope (Q x : ℕ) (hQ : 0 < Q) :
    2 * x ≤ 19 * bandPrefix x (19 * Q) (2 * Q) ∧
      19 * bandPrefix x (19 * Q) (2 * Q) ≤ 2 * x + 34 * Q := by
  have hdiv := Nat.div_add_mod x (19 * Q)
  have hmod := Nat.mod_lt x (by omega : 0 < 19 * Q)
  unfold bandPrefix
  rw [Nat.mul_add, show 19 * (x / (19 * Q) * (2 * Q)) =
    2 * (19 * Q * (x / (19 * Q))) by ac_rfl]
  rcases le_total (2 * Q) (x % (19 * Q)) with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

private theorem arcMass_envelope (Q w a b : ℕ) (hQ : 0 < Q) :
    19 * arcMass Q w a b ≤ 38 * w * (b - a) + 34 * Q := by
  have hlo := (bandPrefix_envelope Q (19 * w * a + Q) hQ).1
  have hhi := (bandPrefix_envelope Q (19 * w * b + Q) hQ).2
  have hl := Nat.mul_sub (19 * w) b a
  unfold arcMass
  rw [Nat.mul_sub]
  have hmul : 38 * w * (b - a) = 2 * (19 * w * (b - a)) := by ring
  rw [hmul, hl]
  omega

private def totalDensity (P : List Arc) : ℕ := (P.map fun p => p.2.2).sum

private theorem windowMass_envelope (Q w : ℕ) (P : List Arc) (hQ : 0 < Q) :
    19 * windowMass Q w P ≤ 38 * w * totalMass P + 34 * Q * totalDensity P := by
  unfold windowMass totalMass totalDensity
  rw [← List.foldl_map, ← List.sum_eq_foldl]
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.map_cons, List.sum_cons]
    calc
      _ = p.2.2 * (19 * arcMass Q w p.1 p.2.1) +
          19 * (P.map fun q => q.2.2 * arcMass Q w q.1 q.2.1).sum := by ring
      _ ≤ p.2.2 * (38 * w * (p.2.1 - p.1) + 34 * Q) +
          (38 * w * (P.map fun q => q.2.2 * (q.2.1 - q.1)).sum +
            34 * Q * (P.map fun q => q.2.2).sum) :=
        Nat.add_le_add (Nat.mul_le_mul_left p.2.2 (arcMass_envelope Q w p.1 p.2.1 hQ)) ih
      _ = _ := by ring

private theorem highChecked {Q n d : ℕ} {P : List Arc} {T U W : ℕ}
    (hQ : 0 < Q) (hT : totalMass P = T) (hU : 1023 ≤ U)
    (hprefix : ∀ w ∈ List.range' 1024 (U - 1023), windowBound Q n d P T w)
    (hslope : 38 * d ≤ 361 * n)
    (hbound : d * (34 * Q * totalDensity P) ≤ (361 * n - 38 * d) * (U + 1) * T) :
    ∀ w ∈ List.range' 1024 (W - 1023), windowBound Q n d P T w := by
  intro w hw
  rw [List.mem_range'_1] at hw
  by_cases h : w ≤ U
  · exact hprefix w (List.mem_range'_1.mpr ⟨hw.1, by omega⟩)
  have hrest := hbound.trans (Nat.mul_le_mul_right T
    (Nat.mul_le_mul_left (361 * n - 38 * d) (show U + 1 ≤ w by omega)))
  have henv := Nat.mul_le_mul_left d (windowMass_envelope Q w P hQ)
  rw [hT] at henv
  unfold windowBound
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 19)
  calc
    _ = d * (19 * windowMass Q w P) := by ring
    _ ≤ d * (38 * w * T + 34 * Q * totalDensity P) := henv
    _ = 38 * d * w * T + d * (34 * Q * totalDensity P) := by ring
    _ ≤ 38 * d * w * T + (361 * n - 38 * d) * w * T := Nat.add_le_add_left hrest _
    _ = (38 * d + (361 * n - 38 * d)) * w * T := by ring
    _ = _ := by rw [Nat.add_sub_of_le hslope]; ring


private def inside (Q : ℕ) (p : Arc) (v : ℕ) : Prop :=
  (19 * (v * p.1 / Q) + 1) * Q ≤ 19 * v * p.1 ∧
    19 * v * p.2.1 ≤ (19 * (v * p.1 / Q) + 18) * Q

private def checkInside (M Q : ℕ) (P : List Arc) : Bool :=
  P.all fun p => p.1.blt p.2.1 && (List.range' (M - 6) 13).all fun v =>
    ((19 * (v * p.1 / Q) + 1) * Q).ble (19 * v * p.1) &&
      (19 * v * p.2.1).ble ((19 * (v * p.1 / Q) + 18) * Q)

private theorem insideChecked {M Q : ℕ} {P : List Arc} (h : checkInside M Q P = true) :
    ∀ p ∈ P, p.1 < p.2.1 ∧ ∀ v ∈ List.range' (M - 6) 13, inside Q p v := by
  intro p hp
  have hp' := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h p hp)
  refine ⟨Eq.mp Nat.blt_eq hp'.1, ?_⟩
  intro v hv
  have hv' := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hp'.2 v hv)
  exact ⟨Eq.mp Nat.ble_eq hv'.1, Eq.mp Nat.ble_eq hv'.2⟩

private def tailBound (Q W bn bd : ℕ) (P : List Arc) (T : ℕ) : Prop :=
  bd * (P.map fun p => p.2.2 * min (361 * (W + 1) * (p.2.1 - p.1))
      (38 * (W + 1) * (p.2.1 - p.1) + 42 * Q)).sum ≤ bn * (361 * (W + 1) * T)

private def windowExpr (Q n d : ℕ) (P : List Arc) (w : ℕ) : Prop :=
  d * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
    fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
    ≤ n * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)

private instance (Q W bn bd : ℕ) (P : List Arc) (T : ℕ) :
    Decidable (tailBound Q W bn bd P T) := by
  unfold tailBound
  infer_instance

private theorem weakenBound {Q an ad bn bd : ℕ} {P : List Arc} {T w : ℕ}
    (hbd : 0 < bd) (hab : bn * ad ≤ an * bd) (h : windowBound Q bn bd P T w) :
    windowBound Q an ad P T w := by
  unfold windowBound at h ⊢
  apply Nat.le_of_mul_le_mul_left _ hbd
  calc
    bd * (ad * windowMass Q w P) = ad * (bd * windowMass Q w P) := by ac_rfl
    _ ≤ ad * (bn * (19 * w * T)) := Nat.mul_le_mul_left _ h
    _ = (bn * ad) * (19 * w * T) := by ac_rfl
    _ ≤ (an * bd) * (19 * w * T) := Nat.mul_le_mul_right _ hab
    _ = bd * (an * (19 * w * T)) := by ac_rfl

private theorem exposeWindow {M Q n d : ℕ} {P : List Arc} {T w : ℕ}
    (hQ : 0 < Q) (hP : ∀ p ∈ P, p.1 < p.2.1 ∧ ∀ v ∈ List.range' (M - 6) 13, inside Q p v)
    (hT : totalMass P = T) (h : windowBound Q n d P T w) :
    windowExpr Q n d P w := by
  unfold windowExpr
  unfold windowBound windowMass at h
  rw [← hT, totalMass, ← List.foldl_map, ← List.sum_eq_foldl] at h
  rw [List.map_congr_left (fun p hp => by rw [arcMass_eq Q w p.1 p.2.1 hQ (hP p hp).1.le])]
  exact h

private def Case (M : ℕ) : Prop :=
  ∃ (Q W an ad bn bd : ℕ) (P : List Arc),
    0 < Q ∧ 1023 ≤ W ∧ 0 < ad ∧ 0 < bd ∧ bn * ad ≤ an * bd ∧
      4 * an * bd + bn * ad < ad * bd ∧ 0 < totalMass P ∧
      (∀ p ∈ P, p.1 < p.2.1 ∧ ∀ v ∈ List.range' (M - 6) 13, inside Q p v) ∧
      (∀ w ∈ List.range' 1 W, windowExpr Q an ad P w) ∧
      (∀ w ∈ List.range' 1024 (W - 1023), windowExpr Q bn bd P w) ∧
      tailBound Q W bn bd P (totalMass P)

private theorem caseChecked {M Q W an ad bn bd : ℕ} {P : List Arc} {T : ℕ}
    (hQ : 0 < Q) (hW : 1023 ≤ W) (had : 0 < ad) (hbd : 0 < bd)
    (hab : bn * ad ≤ an * bd) (hbudget : 4 * an * bd + bn * ad < ad * bd)
    (hTpos : 0 < T) (hT : totalMass P = T)
    (hinside : checkInside M Q P = true)
    (hsmall : ∀ w ∈ List.range' 1 1023, windowBound Q an ad P T w)
    (hlarge : ∀ w ∈ List.range' 1024 (W - 1023), windowBound Q bn bd P T w)
    (htail : tailBound Q W bn bd P T) : Case M := by
  have hP := insideChecked hinside
  refine ⟨Q, W, an, ad, bn, bd, P, hQ, hW, had, hbd, hab, hbudget,
    hT ▸ hTpos, hP, ?_, fun w hw => exposeWindow hQ hP hT (hlarge w hw), hT ▸ htail⟩
  intro w hw
  have hw' := List.mem_range'_1.mp hw
  apply exposeWindow hQ hP hT
  by_cases hs : w < 1024
  · exact hsmall w (List.mem_range'_1.mpr ⟨hw'.1, hs⟩)
  -- The stronger large-speed bound also proves the bound required on the full range.
  · exact weakenBound hbd hab (hlarge w (List.mem_range'_1.mpr ⟨by omega, by omega⟩))

end RunnerProof

namespace RunnerProof

private def checkInsideGroup (lo hi Q : ℕ) (P : List Arc) : Bool :=
  P.all fun p => p.1.blt p.2.1 && (List.range' (lo - 6) (hi + 7 - (lo - 6))).all fun v =>
    ((19 * (v * p.1 / Q) + 1) * Q).ble (19 * v * p.1) &&
      (19 * v * p.2.1).ble ((19 * (v * p.1 / Q) + 18) * Q)

private theorem checkInside_of_group {lo hi M Q : ℕ} {P : List Arc}
    (hlo : 6 ≤ lo) (hMl : lo ≤ M) (hMh : M ≤ hi)
    (h : checkInsideGroup lo hi Q P = true) : checkInside M Q P = true := by
  apply List.all_eq_true.mpr
  intro p hp
  have hp' := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h p hp)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hp'.1, List.all_eq_true.mpr ?_⟩
  intro v hv
  apply List.all_eq_true.mp hp'.2
  rw [List.mem_range'_1] at hv ⊢
  omega

private theorem groupChecked {lo hi Q W an ad bn bd : ℕ} {P : List Arc} {T : ℕ}
    (hlo : 6 ≤ lo)
    (hQ : 0 < Q) (hW : 1023 ≤ W) (had : 0 < ad) (hbd : 0 < bd)
    (hab : bn * ad ≤ an * bd) (hbudget : 4 * an * bd + bn * ad < ad * bd)
    (hTpos : 0 < T) (hT : totalMass P = T)
    (hinside : checkInsideGroup lo hi Q P = true)
    (hsmall : ∀ w ∈ List.range' 1 1023, windowBound Q an ad P T w)
    (hlarge : ∀ w ∈ List.range' 1024 (W - 1023), windowBound Q bn bd P T w)
    (htail : tailBound Q W bn bd P T) : ∀ M, lo ≤ M → M ≤ hi → Case M := by
  intro M hMl hMh
  exact caseChecked hQ hW had hbd hab hbudget hTpos hT
    (checkInside_of_group hlo hMl hMh hinside) hsmall hlarge htail

end RunnerProof

namespace RunnerProof

private def arcs61 : List Arc := [
  (19139, 27819, 9),
  (37321, 42105, 8),
  (55503, 56390, 64),
  (164965, 165789, 9),
  (194816, 195488, 14),
  (197768, 199043, 18),
  (204282, 205108, 32),
  (243610, 244690, 20),
  (247140, 249060, 27),
  (250940, 252945, 16),
  (282073, 282456, 33),
  (324304, 326315, 22),
  (329324, 332409, 6),
  (340226, 342105, 25),
  (394737, 395644, 28),
  (400957, 402199, 10),
  (404433, 405034, 14),
  (429512, 429959, 45),
  (479024, 481203, 20),
  (486467, 489952, 2)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case61 : ∀ M, 61 ≤ M → M ≤ 64 → Case M := by
  exact groupChecked (lo := 61) (hi := 64) (Q := 1000000) (W := 1023)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs61) (T := 584147)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (blocksChecked (by decide +kernel))
    (by decide)

private def arcs65 : List Arc := [
  (34791, 39829, 22),
  (51740, 53342, 50),
  (141587, 142021, 64),
  (143693, 144164, 55),
  (167544, 168272, 51),
  (195176, 195858, 38),
  (247297, 249122, 12),
  (250878, 252779, 14),
  (325036, 327006, 19),
  (334211, 337126, 13),
  (339876, 341744, 24),
  (345126, 346491, 27),
  (395108, 395989, 60),
  (400878, 402046, 55),
  (404075, 404694, 19),
  (480174, 482456, 25),
  (487198, 490633, 30)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case65 : ∀ M, 65 ≤ M → M ≤ 68 → Case M := by
  exact groupChecked (lo := 65) (hi := 68) (Q := 1000000) (W := 1023)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs65) (T := 802148)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (blocksChecked (by decide +kernel))
    (by decide)

private def arcs69 : List Arc := [
  (16709, 24966, 3),
  (32582, 37786, 32),
  (48455, 50607, 49),
  (165105, 165869, 64),
  (195489, 196172, 46),
  (244265, 245344, 82),
  (247437, 249177, 19),
  (250823, 252631, 12),
  (254804, 255735, 45),
  (286550, 286950, 38),
  (321188, 322267, 21),
  (325359, 327302, 29),
  (329640, 332497, 13),
  (334169, 336978, 42),
  (339272, 341412, 18),
  (344573, 345479, 26),
  (395430, 395989, 46),
  (400810, 401913, 125),
  (403771, 404694, 103),
  (429407, 429824, 256),
  (481204, 483552, 67),
  (487855, 491228, 33)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case69 : ∀ M, 69 ≤ M → M ≤ 72 → Case M := by
  exact groupChecked (lo := 69) (hi := 72) (Q := 1000000) (W := 1023)
    (an := 199) (ad := 1000) (bn := 199) (bd := 1000) (P := arcs69) (T := 1507626)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (blocksChecked (by decide +kernel))
    (by decide)

private def arcs73 : List Arc := [
  (15711, 23748, 6),
  (30637, 35943, 26),
  (45562, 48138, 78),
  (141701, 142105, 256),
  (165224, 165935, 124),
  (200752, 201865, 59),
  (203662, 204453, 127),
  (244545, 245614, 97),
  (247564, 249226, 95),
  (254517, 255455, 50),
  (321638, 322755, 45),
  (325658, 327572, 20),
  (334097, 336842, 50),
  (339010, 340821, 60),
  (344070, 345029, 49),
  (393072, 393624, 108),
  (398111, 399248, 94),
  (403771, 404397, 66),
  (482132, 484520, 108),
  (488447, 491751, 25)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case73 : ∀ M, 73 ≤ M → M ≤ 76 → Case M := by
  exact groupChecked (lo := 73) (hi := 76) (Q := 1000000) (W := 1023)
    (an := 99) (ad := 500) (bn := 99) (bd := 500) (P := arcs73) (T := 1983061)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (blocksChecked (by decide +kernel))
    (by decide)

private def arcs77 : List Arc := [
  (28911, 34271, 4),
  (42995, 45899, 39),
  (195764, 196441, 18),
  (203414, 204185, 43),
  (244799, 245854, 10),
  (250731, 252377, 49),
  (254263, 255201, 29),
  (284601, 285030, 64),
  (322056, 323202, 9),
  (326194, 328046, 34),
  (334065, 336597, 17),
  (338770, 340557, 10),
  (398225, 399298, 25),
  (400702, 401797, 26),
  (403509, 404135, 57),
  (429255, 429620, 23),
  (482973, 485380, 46),
  (488985, 492216, 5)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case77 : ∀ M, 77 ≤ M → M ≤ 80 → Case M := by
  exact groupChecked (lo := 77) (hi := 80) (Q := 1000000) (W := 1023)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs77) (T := 686342)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (blocksChecked (by decide +kernel))
    (by decide)

private def arcs81 : List Arc := [
  (27369, 32748, 15),
  (40702, 43859, 15),
  (54036, 54970, 64),
  (196008, 196675, 22),
  (198287, 199298, 24),
  (203198, 203947, 22),
  (245030, 246069, 38),
  (247783, 249307, 16),
  (250693, 252268, 13),
  (322808, 323991, 22),
  (326435, 328254, 18),
  (330144, 332631, 20),
  (338346, 340311, 10),
  (395961, 396761, 46),
  (403281, 403903, 39),
  (478363, 479298, 23),
  (483738, 486149, 26),
  (489474, 492631, 14)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case81 : ∀ M, 81 ≤ M → M ≤ 84 → Case M := by
  exact groupChecked (lo := 81) (hi := 84) (Q := 1000000) (W := 1023)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs81) (T := 645178)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (blocksChecked (by decide +kernel))
    (by decide)

private def arcs85 : List Arc := [
  (25983, 31354, 42),
  (38641, 41993, 64),
  (51300, 52631, 34),
  (165414, 166040, 76),
  (196225, 196881, 147),
  (200658, 201567, 4),
  (203198, 203735, 149),
  (242337, 243260, 102),
  (245241, 246263, 164),
  (247878, 249342, 28),
  (250658, 252168, 91),
  (253831, 254759, 6),
  (281491, 281733, 133),
  (319709, 320337, 7),
  (323147, 324342, 52),
  (326660, 328447, 139),
  (330348, 332683, 66),
  (338158, 339865, 8),
  (346329, 347254, 7),
  (396183, 396956, 256),
  (400658, 401601, 111),
  (403081, 403695, 12),
  (473685, 474342, 106),
  (479284, 480346, 91),
  (484437, 486842, 110),
  (489922, 493004, 14)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case85 : ∀ M, 85 ≤ M → M ≤ 88 → Case M := by
  exact groupChecked (lo := 85) (hi := 88) (Q := 1000000) (W := 1023)
    (an := 199) (ad := 1000) (bn := 199) (bd := 1000) (P := arcs85) (T := 2464012)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (blocksChecked (by decide +kernel))
    (by decide)

private def arcs89 : List Arc := [
  (36779, 40279, 174),
  (48827, 50483, 30),
  (167294, 167867, 138),
  (196419, 197062, 97),
  (242660, 243574, 84),
  (245436, 246439, 2),
  (247966, 249373, 2),
  (250627, 252077, 226),
  (253647, 254564, 122),
  (283181, 283492, 87),
  (286341, 286674, 136),
  (323465, 324667, 88),
  (327068, 328792, 11),
  (330440, 332706, 37),
  (333960, 336197, 34),
  (337984, 339663, 223),
  (394177, 394736, 217),
  (396382, 396956, 87),
  (400620, 401519, 256),
  (402904, 403695, 247),
  (474770, 475563, 236),
  (480129, 481293, 12),
  (485079, 487468, 181),
  (490333, 493341, 8)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case89 : ∀ M, 89 ≤ M → M ≤ 92 → Case M := by
  exact groupChecked (lo := 89) (hi := 92) (Q := 1000000) (W := 1023)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs89) (T := 3307048)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (blocksChecked (by decide +kernel))
    (by decide)

private def arcs93 : List Arc := [
  (23594, 28895, 5),
  (35088, 38699, 9),
  (46582, 48503, 7),
  (140527, 140732, 62),
  (141946, 142278, 54),
  (145030, 145285, 60),
  (165492, 166081, 19),
  (200585, 201488, 14),
  (202839, 203544, 23),
  (245615, 246599, 21),
  (248046, 249401, 16),
  (281799, 282036, 64),
  (324046, 325251, 17),
  (327254, 328947, 10),
  (337671, 339473, 12),
  (398497, 399415, 10),
  (402904, 403508, 28),
  (480909, 482153, 21),
  (485670, 488038, 14)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case93 : ∀ M, 93 ≤ M → M ≤ 96 → Case M := by
  exact groupChecked (lo := 93) (hi := 96) (Q := 1000000) (W := 1818)
    (an := 203) (ad := 1000) (bn := 18799) (bd := 100000) (P := arcs93) (T := 360356)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1472) (W := 1818) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs97 : List Arc := [
  (22557, 27805, 6),
  (33546, 37239, 7),
  (55524, 56107, 40),
  (140527, 140732, 33),
  (144873, 145120, 64),
  (196595, 197223, 14),
  (198610, 199445, 8),
  (200555, 201417, 8),
  (243230, 244120, 6),
  (245780, 246745, 16),
  (248121, 249427, 6),
  (250573, 251916, 15),
  (327430, 329091, 14),
  (337529, 339126, 14),
  (344652, 345647, 6),
  (398570, 399445, 9),
  (402746, 403340, 28),
  (476692, 477688, 13),
  (481629, 482938, 7),
  (486216, 488558, 5)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case97 : ∀ M, 97 ≤ M → M ≤ 100 → Case M := by
  exact groupChecked (lo := 97) (hi := 100) (Q := 1000000) (W := 1505)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs97) (T := 284271)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1218) (W := 1505) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs101 : List Arc := [
  (32133, 35885, 18),
  (42660, 44976, 26),
  (53186, 54066, 64),
  (198610, 199445, 36),
  (200555, 201352, 20),
  (245934, 246880, 35),
  (248190, 249451, 31),
  (250549, 251844, 9),
  (324562, 325761, 17),
  (327752, 329354, 24),
  (333882, 335885, 2),
  (337397, 338966, 24),
  (340749, 342105, 20),
  (396723, 397422, 59),
  (398636, 399445, 34),
  (402605, 403186, 16),
  (477548, 478618, 42),
  (482297, 483656, 27),
  (486722, 489035, 20)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case101 : ∀ M, 101 ≤ M → M ≤ 104 → Case M := by
  exact groupChecked (lo := 101) (hi := 104) (Q := 1000000) (W := 1023)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs101) (T := 647477)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (blocksChecked (by decide +kernel))
    (by decide)

private def arcs105 : List Arc := [
  (30835, 34626, 11),
  (40936, 43397, 9),
  (144737, 144976, 64),
  (198673, 199473, 16),
  (248254, 249473, 24),
  (325024, 326211, 12),
  (327900, 329473, 15),
  (337155, 338815, 8),
  (340527, 341643, 13),
  (396871, 397547, 21),
  (400527, 401315, 23),
  (426414, 426673, 64),
  (427752, 428070, 36),
  (429073, 429362, 52),
  (478342, 479473, 16),
  (482918, 484316, 18),
  (487192, 489473, 9)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case105 : ∀ M, 105 ≤ M → M ≤ 108 → Case M := by
  exact groupChecked (lo := 105) (hi := 108) (Q := 1000000) (W := 1691)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs105) (T := 325990)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1369) (W := 1691) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs109 : List Arc := [
  (29638, 33452, 12),
  (39346, 41926, 5),
  (49055, 50401, 3),
  (197032, 197616, 27),
  (198730, 199498, 6),
  (243936, 244786, 8),
  (246209, 247117, 8),
  (248314, 249493, 14),
  (250507, 251716, 7),
  (283652, 283920, 64),
  (286216, 286498, 31),
  (325237, 326417, 9),
  (328040, 329586, 13),
  (337045, 338537, 8),
  (340317, 341430, 9),
  (395199, 395729, 16),
  (400502, 401259, 17),
  (402362, 403047, 22),
  (429073, 429362, 43),
  (479083, 480263, 25),
  (483497, 484925, 13),
  (487630, 489878, 7)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case109 : ∀ M, 109 ≤ M → M ≤ 112 → Case M := by
  exact groupChecked (lo := 109) (hi := 112) (Q := 1000000) (W := 1730)
    (an := 51) (ad := 250) (bn := 18399) (bd := 100000) (P := arcs109) (T := 313326)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1401) (W := 1730) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs113 : List Arc := [
  (28530, 32355, 15),
  (37876, 40552, 5),
  (47221, 48748, 7),
  (56567, 56945, 55),
  (144619, 144849, 64),
  (167154, 167624, 20),
  (197153, 197724, 37),
  (202318, 202943, 33),
  (244140, 244976, 15),
  (248369, 249512, 14),
  (250488, 251658, 16),
  (322750, 323586, 11),
  (328301, 329792, 15),
  (333821, 335634, 9),
  (336941, 338408, 9),
  (339933, 341228, 10),
  (395401, 395922, 34),
  (402362, 402919, 30),
  (479774, 480994, 31),
  (484038, 485489, 12),
  (488039, 490253, 12)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case113 : ∀ M, 113 ≤ M → M ≤ 116 → Case M := by
  exact groupChecked (lo := 113) (hi := 116) (Q := 1000000) (W := 1574)
    (an := 203) (ad := 1000) (bn := 18799) (bd := 100000) (P := arcs113) (T := 405623)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1274) (W := 1574) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs117 : List Arc := [
  (27502, 31328, 5),
  (36511, 39264, 14),
  (45520, 47201, 8),
  (54529, 55137, 51),
  (197153, 197724, 25),
  (198831, 199542, 10),
  (246450, 247321, 15),
  (248422, 249530, 8),
  (250470, 251604, 16),
  (283772, 284029, 64),
  (325815, 326967, 16),
  (331070, 332859, 6),
  (336749, 338285, 7),
  (339756, 340852, 19),
  (397244, 397764, 20),
  (402256, 402801, 32),
  (429042, 429317, 41),
  (480422, 481672, 9),
  (484545, 486012, 24),
  (488422, 490601, 10)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case117 : ∀ M, 117 ≤ M → M ≤ 120 → Case M := by
  exact groupChecked (lo := 117) (hi := 120) (Q := 1000000) (W := 1788)
    (an := 41) (ad := 200) (bn := 17999) (bd := 100000) (P := arcs117) (T := 348139)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1448) (W := 1788) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs121 : List Arc := [
  (26545, 30364, 7),
  (35241, 38056, 5),
  (43936, 45748, 8),
  (52632, 53441, 29),
  (165769, 166228, 24),
  (200458, 201142, 9),
  (202123, 202713, 10),
  (246559, 247413, 12),
  (248471, 249546, 8),
  (282683, 282894, 64),
  (323482, 324336, 13),
  (325990, 327132, 15),
  (328537, 329977, 11),
  (336661, 338056, 7),
  (397244, 397859, 25),
  (398849, 399542, 21),
  (402160, 402692, 11),
  (481029, 482304, 16),
  (488781, 490925, 13)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case121 : ∀ M, 121 ≤ M → M ≤ 124 → Case M := by
  exact groupChecked (lo := 121) (hi := 124) (Q := 1000000) (W := 1672)
    (an := 51) (ad := 250) (bn := 18399) (bd := 100000) (P := arcs121) (T := 272078)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1354) (W := 1672) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs125 : List Arc := [
  (25653, 29457, 8),
  (34056, 36920, 10),
  (42460, 44383, 6),
  (144422, 144636, 64),
  (202123, 202611, 20),
  (203680, 204146, 26),
  (244677, 245470, 30),
  (246662, 247498, 25),
  (250439, 251506, 19),
  (288422, 288651, 57),
  (326157, 327288, 19),
  (328751, 330143, 7),
  (333772, 335428, 12),
  (339278, 340510, 14),
  (397349, 397946, 31),
  (400439, 401116, 15),
  (403804, 404178, 28),
  (481599, 482894, 21),
  (485468, 486952, 26)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case125 : ∀ M, 125 ≤ M → M ≤ 128 → Case M := by
  exact groupChecked (lo := 125) (hi := 128) (Q := 1000000) (W := 1723)
    (an := 203) (ad := 1000) (bn := 18799) (bd := 100000) (P := arcs125) (T := 357464)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1394) (W := 1723) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs129 : List Arc := [
  (24819, 28604, 5),
  (32949, 35850, 6),
  (41079, 43096, 12),
  (142184, 142439, 37),
  (167085, 167499, 17),
  (197465, 197994, 21),
  (244835, 245614, 29),
  (246759, 247578, 10),
  (250425, 251461, 14),
  (286132, 286377, 32),
  (287230, 287480, 64),
  (323917, 324775, 17),
  (326469, 327578, 9),
  (333762, 335382, 7),
  (336422, 337848, 12),
  (339135, 340198, 6),
  (395916, 396407, 25),
  (397446, 397946, 20),
  (400422, 401075, 21),
  (482136, 483446, 22),
  (485889, 487376, 15)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case129 : ∀ M, 129 ≤ M → M ≤ 132 → Case M := by
  exact groupChecked (lo := 129) (hi := 132) (Q := 1000000) (W := 1621)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs129) (T := 303752)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1312) (W := 1621) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs133 : List Arc := [
  (31911, 34840, 11),
  (39785, 41882, 17),
  (55533, 55967, 61),
  (144339, 144546, 64),
  (201959, 202517, 25),
  (244983, 245748, 26),
  (250412, 251419, 24),
  (254252, 254945, 19),
  (324315, 325173, 15),
  (326615, 327713, 8),
  (328948, 330294, 21),
  (331357, 332925, 7),
  (338998, 340052, 11),
  (396063, 396544, 31),
  (398933, 399595, 32),
  (401990, 402499, 21),
  (428968, 429206, 50),
  (475551, 476151, 24),
  (482643, 483963, 19),
  (486287, 487774, 20)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case133 : ∀ M, 133 ≤ M → M ≤ 136 → Case M := by
  exact groupChecked (lo := 133) (hi := 136) (Q := 1000000) (W := 1711)
    (an := 201) (ad := 1000) (bn := 19599) (bd := 100000) (P := arcs133) (T := 379159)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1385) (W := 1711) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs137 : List Arc := [
  (30937, 33886, 6),
  (38570, 40735, 23),
  (46204, 47584, 17),
  (53837, 54434, 64),
  (197554, 198071, 29),
  (200390, 201023, 15),
  (245124, 245875, 36),
  (250399, 251380, 24),
  (284062, 284287, 53),
  (286111, 286345, 51),
  (326755, 327842, 17),
  (329128, 330431, 11),
  (336280, 337568, 20),
  (338742, 339912, 18),
  (394737, 395129, 30),
  (398970, 399610, 30),
  (401914, 402412, 36),
  (476226, 476874, 18),
  (483122, 484449, 37),
  (486662, 488147, 20)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case137 : ∀ M, 137 ≤ M → M ≤ 140 → Case M := by
  exact groupChecked (lo := 137) (hi := 140) (Q := 1000000) (W := 1834)
    (an := 51) (ad := 250) (bn := 18399) (bd := 100000) (P := arcs137) (T := 447067)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1485) (W := 1834) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs141 : List Arc := [
  (30020, 32982, 6),
  (37427, 39649, 18),
  (52242, 52982, 21),
  (143234, 143475, 37),
  (196302, 196696, 13),
  (197637, 198142, 24),
  (200390, 200989, 16),
  (245256, 245995, 27),
  (248676, 249613, 7),
  (250387, 251342, 7),
  (254005, 254680, 23),
  (285088, 285338, 64),
  (327018, 328082, 17),
  (333724, 335217, 7),
  (336151, 337482, 10),
  (338623, 339649, 15),
  (394916, 395304, 31),
  (397621, 398169, 28),
  (400390, 401002, 8),
  (476864, 477554, 25),
  (483575, 484907, 25),
  (487018, 488499, 9)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case141 : ∀ M, 141 ≤ M → M ≤ 144 → Case M := by
  exact groupChecked (lo := 141) (hi := 144) (Q := 1000000) (W := 1795)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs141) (T := 327159)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1453) (W := 1795) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs145 : List Arc := [
  (29156, 32125, 11),
  (36350, 38619, 18),
  (167033, 167432, 20),
  (197715, 198208, 20),
  (201818, 202270, 28),
  (245382, 246108, 40),
  (247096, 247853, 15),
  (250376, 251307, 12),
  (253892, 254557, 11),
  (322715, 323362, 13),
  (325018, 325867, 20),
  (327142, 328195, 20),
  (336091, 337320, 10),
  (338509, 339525, 13),
  (400376, 400969, 11),
  (401780, 402255, 47),
  (403257, 403624, 32),
  (427978, 428195, 64),
  (428948, 429176, 50),
  (477469, 478195, 19),
  (480862, 481635, 16),
  (484005, 485338, 28),
  (487355, 488829, 8)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case145 : ∀ M, 145 ≤ M → M ≤ 148 → Case M := by
  exact groupChecked (lo := 145) (hi := 148) (Q := 1000000) (W := 1876)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs145) (T := 375986)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1519) (W := 1876) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs149 : List Arc := [
  (28341, 31312, 6),
  (35334, 37641, 22),
  (42327, 43970, 5),
  (56313, 56628, 26),
  (142276, 142499, 64),
  (167033, 167402, 20),
  (197788, 198269, 28),
  (201755, 202198, 40),
  (245501, 246214, 40),
  (247169, 247912, 30),
  (250366, 251273, 5),
  (323118, 323774, 14),
  (325176, 326023, 14),
  (327261, 328303, 33),
  (329448, 330671, 11),
  (338295, 339406, 7),
  (396446, 396899, 25),
  (397774, 398233, 15),
  (401719, 402255, 32),
  (478043, 478801, 11),
  (481346, 482149, 20),
  (484412, 485745, 28),
  (487675, 489142, 10)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case149 : ∀ M, 149 ≤ M → M ≤ 152 → Case M := by
  exact groupChecked (lo := 149) (hi := 152) (Q := 1000000) (W := 1778)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs149) (T := 381582)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1440) (W := 1778) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs153 : List Arc := [
  (27569, 30539, 14),
  (34372, 36712, 19),
  (54780, 55230, 64),
  (165941, 166315, 39),
  (196536, 196920, 29),
  (197856, 198326, 60),
  (201696, 202198, 33),
  (245615, 246315, 32),
  (247239, 247968, 15),
  (250356, 251241, 18),
  (253685, 254331, 16),
  (323309, 323968, 12),
  (327486, 328505, 28),
  (335924, 337171, 7),
  (338194, 339181, 11),
  (340495, 341288, 27),
  (342636, 343421, 8),
  (401719, 402184, 28),
  (478588, 479374, 18),
  (481807, 482635, 14),
  (484799, 486130, 27),
  (487980, 489437, 15)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case153 : ∀ M, 153 ≤ M → M ≤ 156 → Case M := by
  exact groupChecked (lo := 153) (hi := 156) (Q := 1000000) (W := 1766)
    (an := 203) (ad := 1000) (bn := 18799) (bd := 100000) (P := arcs153) (T := 425198)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1429) (W := 1766) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs157 : List Arc := [
  (26839, 29803, 4),
  (33462, 35827, 22),
  (40084, 41851, 6),
  (53329, 53899, 64),
  (165968, 166329, 34),
  (197856, 198326, 44),
  (200340, 200898, 15),
  (202959, 203378, 16),
  (245722, 246411, 14),
  (247306, 248022, 31),
  (253589, 254226, 13),
  (327592, 328601, 16),
  (329590, 330777, 8),
  (338097, 339074, 8),
  (340214, 341142, 24),
  (342452, 343056, 15),
  (395387, 395762, 34),
  (399096, 399660, 14),
  (401663, 402118, 22),
  (402940, 403297, 23),
  (479107, 479916, 24),
  (485168, 486495, 22),
  (488269, 489717, 19)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case157 : ∀ M, 157 ≤ M → M ≤ 160 → Case M := by
  exact groupChecked (lo := 157) (hi := 160) (Q := 1000000) (W := 1665)
    (an := 201) (ad := 1000) (bn := 19599) (bd := 100000) (P := arcs157) (T := 378896)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1347) (W := 1665) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs161 : List Arc := [
  (26147, 29102, 9),
  (32598, 34984, 30),
  (39050, 40866, 9),
  (167005, 167349, 43),
  (196742, 197116, 28),
  (197920, 198380, 44),
  (201589, 202067, 64),
  (245825, 246502, 38),
  (250338, 251181, 38),
  (253498, 254126, 36),
  (255113, 255639, 57),
  (285168, 285387, 57),
  (323840, 324505, 19),
  (325756, 326585, 26),
  (327695, 328692, 30),
  (335824, 336966, 10),
  (337915, 338972, 29),
  (395525, 395895, 46),
  (397908, 398401, 34),
  (401610, 402055, 17),
  (479602, 480431, 23),
  (482663, 483531, 31),
  (485519, 486842, 50)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case161 : ∀ M, 161 ≤ M → M ≤ 164 → Case M := by
  exact groupChecked (lo := 161) (hi := 164) (Q := 1000000) (W := 1645)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs161) (T := 573092)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1332) (W := 1645) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs165 : List Arc := [
  (31778, 34180, 23),
  (38067, 39927, 5),
  (44357, 45674, 19),
  (56935, 57168, 54),
  (165992, 166341, 29),
  (201589, 202007, 34),
  (202777, 203182, 45),
  (204029, 204370, 22),
  (245922, 246588, 36),
  (250329, 251154, 41),
  (253412, 254031, 16),
  (254986, 255507, 17),
  (286042, 286241, 46),
  (325888, 326713, 13),
  (327889, 328865, 28),
  (335731, 336903, 5),
  (337829, 338777, 24),
  (341942, 342717, 17),
  (397969, 398450, 64),
  (401560, 401996, 18),
  (402847, 403200, 16),
  (480074, 480921, 29),
  (483062, 483945, 17),
  (485854, 487171, 37)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case165 : ∀ M, 165 ≤ M → M ≤ 168 → Case M := by
  exact groupChecked (lo := 165) (hi := 168) (Q := 1000000) (W := 1786)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs165) (T := 450350)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1446) (W := 1786) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs169 : List Arc := [
  (30998, 33412, 16),
  (37133, 39030, 4),
  (43268, 44648, 10),
  (55538, 55884, 64),
  (166016, 166353, 18),
  (196925, 197289, 37),
  (200319, 200846, 35),
  (201541, 201951, 22),
  (246016, 246670, 19),
  (247487, 248165, 25),
  (250321, 251127, 19),
  (253330, 253939, 5),
  (324163, 324830, 15),
  (326139, 326953, 14),
  (327981, 328947, 15),
  (335687, 336782, 4),
  (337747, 338685, 14),
  (339713, 340610, 4),
  (394587, 394894, 18),
  (396855, 397273, 14),
  (480524, 481386, 32),
  (483442, 484339, 11),
  (486174, 487483, 18)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case169 : ∀ M, 169 ≤ M → M ≤ 172 → Case M := by
  exact groupChecked (lo := 169) (hi := 172) (Q := 1000000) (W := 1812)
    (an := 201) (ad := 1000) (bn := 19599) (bd := 100000) (P := arcs169) (T := 306272)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1467) (W := 1812) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs173 : List Arc := [
  (30256, 32677, 20),
  (36244, 38172, 8),
  (54208, 54655, 64),
  (196925, 197289, 20),
  (201495, 201951, 13),
  (246105, 246749, 11),
  (247542, 248209, 22),
  (251813, 252458, 18),
  (253251, 253852, 24),
  (324466, 325132, 23),
  (328071, 329026, 10),
  (333647, 334875, 6),
  (337590, 338596, 13),
  (339599, 340370, 15),
  (341633, 342250, 14),
  (396943, 397353, 34),
  (399173, 399690, 37),
  (401513, 401940, 16),
  (403817, 404198, 16),
  (480954, 481829, 29),
  (483806, 484714, 24),
  (486479, 487781, 14)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case173 : ∀ M, 173 ≤ M → M ≤ 176 → Case M := by
  exact groupChecked (lo := 173) (hi := 176) (Q := 1000000) (W := 1750)
    (an := 201) (ad := 1000) (bn := 19599) (bd := 100000) (P := arcs173) (T := 330361)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1417) (W := 1750) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs177 : List Arc := [
  (29548, 31975, 19),
  (35396, 37351, 11),
  (41244, 42727, 4),
  (52940, 53480, 64),
  (166037, 166364, 32),
  (198092, 198522, 25),
  (246190, 246823, 10),
  (247595, 248250, 28),
  (253177, 253769, 20),
  (254640, 255148, 20),
  (322864, 323395, 17),
  (324609, 325275, 14),
  (326373, 327177, 9),
  (328240, 329175, 25),
  (330015, 331089, 11),
  (331808, 333025, 3),
  (341345, 342105, 7),
  (395894, 396249, 45),
  (397026, 397353, 12),
  (398133, 398539, 17),
  (399195, 399699, 40),
  (401469, 401887, 15),
  (481366, 482252, 25),
  (484154, 485072, 27),
  (486771, 488066, 10),
  (489531, 490920, 7)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case177 : ∀ M, 177 ≤ M → M ≤ 180 → Case M := by
  exact groupChecked (lo := 177) (hi := 180) (Q := 1000000) (W := 1722)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs177) (T := 368581)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1394) (W := 1722) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs181 : List Arc := [
  (28873, 31301, 18),
  (34587, 36565, 12),
  (40301, 41828, 6),
  (166057, 166374, 35),
  (198143, 198564, 36),
  (200301, 200779, 12),
  (201412, 201847, 23),
  (202543, 202927, 8),
  (203688, 204018, 16),
  (246271, 246895, 8),
  (247646, 248290, 5),
  (250300, 251055, 24),
  (253105, 253689, 27),
  (254535, 255039, 64),
  (282895, 283040, 45),
  (324749, 325413, 17),
  (326593, 327386, 6),
  (328321, 329246, 26),
  (330068, 331127, 15),
  (337444, 338345, 8),
  (339281, 340145, 6),
  (344931, 345464, 18),
  (396004, 396354, 30),
  (398133, 398580, 37),
  (400301, 400788, 15),
  (402529, 402942, 12),
  (476469, 476973, 12),
  (481760, 482655, 40),
  (484488, 485413, 37)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case181 : ∀ M, 181 ≤ M → M ≤ 184 → Case M := by
  exact groupChecked (lo := 181) (hi := 184) (Q := 1000000) (W := 1912)
    (an := 199) (ad := 1000) (bn := 199) (bd := 1000) (P := arcs181) (T := 401167)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1547) (W := 1912) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs185 : List Arc := [
  (28227, 30656, 6),
  (33814, 35811, 21),
  (39401, 40965, 32),
  (56160, 56429, 47),
  (200293, 200759, 15),
  (202474, 202850, 50),
  (246349, 246963, 34),
  (247694, 248328, 23),
  (250293, 251033, 33),
  (253037, 253613, 21),
  (254435, 254934, 64),
  (323191, 323728, 8),
  (325014, 325676, 29),
  (326698, 327485, 31),
  (328400, 329314, 5),
  (333626, 334780, 15),
  (337308, 338267, 26),
  (339182, 339934, 15),
  (395014, 395315, 59),
  (398182, 398619, 54),
  (401389, 401790, 52),
  (402529, 402865, 42),
  (482138, 483040, 54),
  (484808, 485739, 60)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case185 : ∀ M, 185 ≤ M → M ≤ 188 → Case M := by
  exact groupChecked (lo := 185) (hi := 188) (Q := 1000000) (W := 1824)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs185) (T := 535776)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1477) (W := 1824) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs189 : List Arc := [
  (27611, 30037, 8),
  (33075, 35087, 10),
  (38539, 40138, 20),
  (54933, 55289, 64),
  (197236, 197579, 21),
  (200285, 200759, 20),
  (201373, 201754, 32),
  (245167, 245614, 28),
  (246424, 247028, 21),
  (247741, 248364, 10),
  (250287, 251012, 18),
  (252972, 253539, 21),
  (254339, 254833, 21),
  (326800, 327581, 17),
  (328549, 329445, 23),
  (331902, 333045, 7),
  (337243, 338118, 13),
  (339086, 339834, 24),
  (397179, 397566, 28),
  (401351, 401790, 36),
  (402460, 402792, 17),
  (482501, 483409, 39),
  (485115, 486051, 34)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case189 : ∀ M, 189 ≤ M → M ≤ 192 → Case M := by
  exact groupChecked (lo := 189) (hi := 192) (Q := 1000000) (W := 1811)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs189) (T := 360661)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1466) (W := 1811) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs193 : List Arc := [
  (27020, 29442, 7),
  (32368, 34392, 9),
  (37715, 39343, 23),
  (53758, 54194, 64),
  (198281, 198677, 23),
  (201337, 201754, 30),
  (245264, 245707, 13),
  (246496, 247091, 17),
  (247786, 248398, 10),
  (250280, 250991, 18),
  (252909, 253469, 32),
  (254247, 254736, 35),
  (326994, 327763, 23),
  (330264, 331269, 7),
  (337180, 338046, 14),
  (338903, 339736, 25),
  (340706, 341323, 17),
  (397250, 397630, 44),
  (399256, 399722, 20),
  (401351, 401745, 20),
  (482849, 483762, 40),
  (485410, 486349, 37)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case193 : ∀ M, 193 ≤ M → M ≤ 196 → Case M := by
  exact groupChecked (lo := 193) (hi := 196) (Q := 1000000) (W := 1775)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs193) (T := 365306)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1437) (W := 1775) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs197 : List Arc := [
  (26454, 28870, 4),
  (31690, 33725, 13),
  (36925, 38579, 25),
  (52632, 53142, 64),
  (201303, 201711, 11),
  (202346, 202709, 21),
  (246565, 247151, 24),
  (250275, 250972, 18),
  (252849, 253401, 25),
  (254159, 254643, 40),
  (327087, 327850, 20),
  (328690, 329567, 19),
  (330353, 331333, 7),
  (337061, 337977, 9),
  (338816, 339550, 23),
  (340590, 341206, 17),
  (396301, 396635, 35),
  (398314, 398691, 30),
  (399275, 399730, 44),
  (401316, 401702, 29),
  (402334, 402657, 21),
  (483184, 484100, 32),
  (485693, 486635, 37),
  (488062, 489309, 7)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case197 : ∀ M, 197 ≤ M → M ≤ 200 → Case M := by
  exact groupChecked (lo := 197) (hi := 200) (Q := 1000000) (W := 1809)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs197) (T := 390263)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1464) (W := 1809) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs201 : List Arc := [
  (31040, 33082, 15),
  (36168, 37844, 38),
  (166111, 166400, 55),
  (201270, 201670, 17),
  (203313, 203628, 25),
  (246632, 247208, 64),
  (247870, 248463, 15),
  (250269, 250953, 28),
  (252792, 253336, 12),
  (254075, 254554, 21),
  (255371, 255784, 22),
  (324061, 324605, 32),
  (325611, 326262, 26),
  (327177, 327935, 23),
  (338732, 339461, 16),
  (340369, 341093, 42),
  (396390, 396720, 57),
  (398314, 398724, 46),
  (400270, 400711, 36),
  (402275, 402657, 52),
  (478721, 479323, 8),
  (483506, 484425, 47),
  (485965, 486909, 48)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case201 : ∀ M, 201 ≤ M → M ≤ 204 → Case M := by
  exact groupChecked (lo := 201) (hi := 204) (Q := 1000000) (W := 1942)
    (an := 199) (ad := 1000) (bn := 199) (bd := 1000) (P := arcs201) (T := 476043)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1572) (W := 1942) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs205 : List Arc := [
  (30416, 32464, 16),
  (35441, 37137, 30),
  (55541, 55828, 45),
  (199302, 199736, 3),
  (201270, 201630, 6),
  (202230, 202581, 41),
  (204242, 204511, 33),
  (245532, 245966, 1),
  (246695, 247264, 48),
  (247910, 248494, 20),
  (250264, 250935, 14),
  (252736, 253274, 21),
  (255264, 255674, 38),
  (325720, 326368, 16),
  (327349, 328096, 5),
  (332022, 333071, 21),
  (338571, 339374, 41),
  (340264, 340875, 23),
  (395489, 395779, 4),
  (398354, 398755, 64),
  (400264, 400695, 40),
  (404201, 404511, 38),
  (479121, 479736, 52),
  (483816, 484736, 36),
  (486228, 487172, 18)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case205 : ∀ M, 205 ≤ M → M ≤ 208 → Case M := by
  exact groupChecked (lo := 205) (hi := 208) (Q := 1000000) (W := 1970)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs205) (T := 420035)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1595) (W := 1970) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs209 : List Arc := [
  (29816, 31868, 16),
  (34743, 36455, 15),
  (39669, 41042, 4),
  (54447, 54804, 64),
  (198400, 198773, 10),
  (200257, 200688, 24),
  (203153, 203460, 11),
  (246757, 247317, 19),
  (247948, 248523, 15),
  (250258, 250917, 17),
  (252683, 253213, 32),
  (255160, 255569, 5),
  (325930, 326572, 16),
  (327432, 328173, 9),
  (330517, 331450, 4),
  (333592, 334620, 9),
  (335235, 336162, 4),
  (338494, 339208, 29),
  (340161, 340771, 17),
  (395594, 395881, 50),
  (397443, 397802, 19),
  (400257, 400679, 7),
  (401221, 401623, 51),
  (479506, 480134, 33),
  (481893, 482499, 3),
  (484114, 485036, 24),
  (486480, 487425, 14),
  (488722, 489938, 5)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case209 : ∀ M, 209 ≤ M → M ≤ 212 → Case M := by
  exact groupChecked (lo := 209) (hi := 212) (Q := 1000000) (W := 1995)
    (an := 199) (ad := 1000) (bn := 199) (bd := 1000) (P := arcs209) (T := 327092)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1615) (W := 1995) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs213 : List Arc := [
  (29240, 31294, 9),
  (34071, 35798, 21),
  (43733, 44807, 6),
  (53395, 53816, 64),
  (197490, 197813, 18),
  (201209, 201593, 37),
  (204041, 204306, 4),
  (245694, 246122, 17),
  (246816, 247368, 33),
  (247985, 248552, 13),
  (250254, 250901, 9),
  (251462, 252015, 3),
  (252632, 253155, 8),
  (255061, 255467, 19),
  (324562, 325107, 18),
  (326031, 326670, 24),
  (327512, 328248, 17),
  (329066, 329891, 7),
  (333588, 334603, 12),
  (339965, 340669, 10),
  (397501, 397854, 30),
  (399324, 399749, 22),
  (401221, 401586, 11),
  (402166, 402476, 10),
  (403094, 403428, 7),
  (479877, 480516, 26),
  (482220, 482837, 9),
  (484402, 485323, 33),
  (488926, 490131, 8)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case213 : ∀ M, 213 ≤ M → M ≤ 216 → Case M := by
  exact groupChecked (lo := 213) (hi := 216) (Q := 1000000) (W := 1985)
    (an := 199) (ad := 1000) (bn := 199) (bd := 1000) (P := arcs213) (T := 315712)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1607) (W := 1985) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs217 : List Arc := [
  (28686, 30740, 98),
  (33425, 35165, 414),
  (38165, 39590, 406),
  (52383, 52864, 281),
  (197546, 197864, 515),
  (198436, 198802, 153),
  (200245, 200657, 530),
  (202126, 202465, 900),
  (246873, 247417, 655),
  (248021, 248579, 350),
  (249123, 249751, 218),
  (252583, 253099, 533),
  (253769, 254229, 711),
  (254966, 255369, 558),
  (327667, 328391, 642),
  (332092, 333086, 241),
  (335154, 336050, 43),
  (338276, 339050, 673),
  (339871, 340475, 504),
  (396634, 396950, 40),
  (399340, 399755, 882),
  (403094, 403351, 654),
  (404896, 405168, 1024),
  (480234, 480883, 539),
  (482534, 483162, 579),
  (484679, 485600, 871),
  (489123, 490317, 45)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case217 : ∀ M, 217 ≤ M → M ≤ 220 → Case M := by
  exact groupChecked (lo := 217) (hi := 220) (Q := 1000000) (W := 2043)
    (an := 1999) (ad := 10000) (bn := 1999) (bd := 10000) (P := arcs217) (T := 7856905)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1654) (W := 2043) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs221 : List Arc := [
  (32803, 34553, 6980),
  (37455, 38901, 6051),
  (42106, 43249, 1995),
  (56059, 56292, 41),
  (195882, 196106, 2894),
  (198470, 198830, 3564),
  (199348, 199755, 2100),
  (203008, 203306, 9430),
  (245845, 246266, 1437),
  (246928, 247464, 13387),
  (248055, 248605, 8392),
  (249139, 249756, 480),
  (250244, 250869, 2625),
  (252536, 253045, 7549),
  (253699, 254155, 4503),
  (254874, 255274, 7537),
  (326316, 326946, 8152),
  (327741, 328460, 5225),
  (329179, 329987, 1934),
  (336649, 337488, 1731),
  (338207, 338901, 7217),
  (339780, 340381, 6854),
  (341257, 341874, 3579),
  (396708, 397019, 16384),
  (398463, 398841, 7655),
  (399354, 399755, 2483),
  (400245, 400649, 10504),
  (402067, 402421, 12484),
  (480580, 481237, 9751),
  (482838, 483476, 8447),
  (484946, 485867, 12430)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case221 : ∀ M, 221 ≤ M → M ≤ 224 → Case M := by
  exact groupChecked (lo := 221) (hi := 224) (Q := 1000000) (W := 2047)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs221) (T := 116229006)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1657) (W := 2047) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs225 : List Arc := [
  (32204, 33963, 19),
  (41337, 42510, 15),
  (55035, 55330, 60),
  (144382, 144506, 61),
  (195882, 196106, 33),
  (202030, 202359, 29),
  (203859, 204118, 24),
  (246982, 247510, 31),
  (248089, 248630, 15),
  (254785, 255183, 22),
  (284073, 284210, 64),
  (285319, 285479, 45),
  (327814, 328526, 16),
  (335080, 335980, 14),
  (336603, 337381, 8),
  (338140, 338829, 26),
  (397661, 397951, 25),
  (401138, 401484, 28),
  (480913, 481578, 32),
  (485205, 486124, 24),
  (489497, 490669, 9)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case225 : ∀ M, 225 ≤ M → M ≤ 228 → Case M := by
  exact groupChecked (lo := 225) (hi := 228) (Q := 1000000) (W := 3007)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs225) (T := 267588)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2435) (W := 3007) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs229 : List Arc := [
  (27142, 29190, 28),
  (31627, 33392, 393),
  (36111, 37593, 218),
  (40595, 41795, 90),
  (54048, 54400, 1024),
  (199376, 199766, 302),
  (202876, 203166, 192),
  (245986, 246400, 85),
  (247033, 247554, 312),
  (248121, 248654, 91),
  (250235, 250839, 516),
  (252446, 252942, 386),
  (254700, 255095, 742),
  (327953, 328654, 537),
  (330732, 331602, 156),
  (335057, 335913, 348),
  (338012, 338760, 499),
  (395969, 396243, 809),
  (397661, 397997, 246),
  (398529, 398867, 108),
  (401113, 401484, 865),
  (402021, 402319, 458),
  (481235, 481907, 278),
  (483415, 484068, 314),
  (485455, 486372, 710),
  (487617, 488553, 151)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case229 : ∀ M, 229 ≤ M → M ≤ 232 → Case M := by
  exact groupChecked (lo := 229) (hi := 232) (Q := 1000000) (W := 2043)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs229) (T := 5924214)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1654) (W := 2043) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs233 : List Arc := [
  (31069, 32840, 86),
  (35475, 36972, 17),
  (39880, 41104, 28),
  (53096, 53501, 256),
  (198565, 198906, 59),
  (199389, 199771, 23),
  (201104, 201459, 71),
  (246053, 246464, 89),
  (247083, 247597, 13),
  (248152, 248678, 67),
  (250231, 250825, 39),
  (252403, 252893, 93),
  (253505, 253947, 35),
  (254617, 255009, 5),
  (326664, 327281, 65),
  (328020, 328716, 109),
  (330796, 331647, 21),
  (335034, 335881, 36),
  (337951, 338625, 27),
  (340842, 341447, 47),
  (397710, 398040, 89),
  (399381, 399771, 62),
  (400229, 400608, 31),
  (401113, 401453, 26),
  (402826, 403140, 108),
  (481547, 482225, 84),
  (485696, 486611, 117),
  (489845, 490997, 40)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case233 : ∀ M, 233 ≤ M → M ≤ 236 → Case M := by
  exact groupChecked (lo := 233) (hi := 236) (Q := 1000000) (W := 2012)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs233) (T := 1063589)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 1629) (W := 2012) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs237 : List Arc := [
  (30531, 32306, 17),
  (39189, 40436, 5),
  (43518, 44501, 11),
  (143682, 143816, 46),
  (144905, 145009, 64),
  (199401, 199776, 13),
  (201943, 202261, 25),
  (247131, 247638, 40),
  (248182, 248701, 26),
  (254538, 254927, 19),
  (283553, 283675, 34),
  (325418, 325954, 7),
  (326746, 327359, 11),
  (328085, 328776, 22),
  (337891, 338560, 15),
  (339282, 339948, 6),
  (395279, 395520, 20),
  (396912, 397210, 21),
  (401935, 402225, 14),
  (402826, 403075, 29),
  (404480, 404741, 24),
  (428800, 428947, 41),
  (481848, 482531, 29),
  (485930, 486842, 24)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case237 : ∀ M, 237 ≤ M → M ≤ 240 → Case M := by
  exact groupChecked (lo := 237) (hi := 240) (Q := 1000000) (W := 3551)
    (an := 51) (ad := 250) (bn := 18399) (bd := 100000) (P := arcs237) (T := 234254)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2875) (W := 3551) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs241 : List Arc := [
  (25756, 27789, 4),
  (30012, 31789, 14),
  (38522, 39789, 5),
  (55544, 55789, 40),
  (166205, 166447, 24),
  (196211, 196432, 23),
  (200224, 200591, 14),
  (202754, 203038, 20),
  (247177, 247678, 11),
  (248211, 248723, 7),
  (250224, 250799, 14),
  (251288, 251789, 9),
  (253387, 253820, 9),
  (254461, 254847, 12),
  (283003, 283114, 64),
  (285936, 286078, 33),
  (324211, 324672, 16),
  (326826, 327435, 22),
  (330858, 331690, 6),
  (337775, 338497, 9),
  (396975, 397269, 27),
  (401894, 402225, 17),
  (478124, 478590, 15),
  (482140, 482827, 22),
  (486156, 487065, 11),
  (488211, 489137, 4)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case241 : ∀ M, 241 ≤ M → M ≤ 244 → Case M := by
  exact groupChecked (lo := 241) (hi := 244) (Q := 1000000) (W := 3268)
    (an := 203) (ad := 1000) (bn := 18799) (bd := 100000) (P := arcs241) (T := 194463)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2646) (W := 3268) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs245 : List Arc := [
  (29509, 31288, 15),
  (37878, 39162, 17),
  (54614, 54910, 64),
  (144846, 144949, 63),
  (196211, 196432, 21),
  (201863, 202172, 23),
  (203538, 203789, 27),
  (247222, 247716, 13),
  (249220, 249780, 7),
  (250220, 250786, 12),
  (251267, 251761, 11),
  (252284, 252756, 22),
  (285352, 285499, 63),
  (324319, 324780, 10),
  (325606, 326139, 20),
  (326979, 327582, 17),
  (330916, 331731, 9),
  (332224, 333114, 5),
  (337720, 338375, 8),
  (396211, 396476, 24),
  (398617, 398960, 15),
  (401894, 402180, 27),
  (482422, 483114, 31),
  (484460, 485135, 13),
  (486375, 487280, 15)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case245 : ∀ M, 245 ≤ M → M ≤ 248 → Case M := by
  exact groupChecked (lo := 245) (hi := 248) (Q := 1000000) (W := 3082)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs245) (T := 240259)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2495) (W := 3082) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs249 : List Arc := [
  (29024, 30803, 9),
  (33139, 34679, 9),
  (37254, 38555, 13),
  (53715, 54059, 58),
  (197879, 198167, 16),
  (200215, 200580, 14),
  (202643, 202919, 24),
  (247266, 247753, 20),
  (250216, 250773, 17),
  (253277, 253700, 15),
  (285930, 286068, 64),
  (325786, 326315, 14),
  (327054, 327653, 19),
  (332237, 333116, 6),
  (337666, 338316, 10),
  (340380, 340881, 18),
  (396285, 396548, 32),
  (397846, 398160, 35),
  (402653, 402896, 23),
  (478805, 479292, 20),
  (482696, 483390, 19),
  (484701, 485380, 13),
  (486587, 487489, 15)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case249 : ∀ M, 249 ≤ M → M ≤ 252 → Case M := by
  exact groupChecked (lo := 249) (hi := 252) (Q := 1000000) (W := 3495)
    (an := 103) (ad := 500) (bn := 17599) (bd := 100000) (P := arcs249) (T := 227321)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2829) (W := 3495) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs253 : List Arc := [
  (28554, 30333, 3),
  (36651, 37967, 16),
  (40699, 41783, 11),
  (52845, 53234, 48),
  (243447, 243789, 10),
  (247308, 247789, 13),
  (250213, 250762, 14),
  (252211, 252671, 10),
  (253224, 253643, 15),
  (284252, 284376, 64),
  (285362, 285505, 56),
  (327126, 327722, 18),
  (328446, 329105, 18),
  (334890, 335676, 11),
  (337561, 338259, 6),
  (395553, 395789, 18),
  (400211, 400562, 13),
  (401818, 402097, 24),
  (403439, 403643, 29),
  (482961, 483658, 27),
  (484934, 485616, 10),
  (488751, 489665, 9)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case253 : ∀ M, 253 ≤ M → M ≤ 256 → Case M := by
  exact groupChecked (lo := 253) (hi := 256) (Q := 1000000) (W := 3097)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs253) (T := 191889)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2507) (W := 3097) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs257 : List Arc := [
  (32083, 33636, 7),
  (36067, 37396, 16),
  (40051, 41155, 17),
  (55987, 56193, 52),
  (201790, 202089, 16),
  (243547, 243887, 19),
  (247349, 247824, 24),
  (250209, 250750, 19),
  (252176, 252631, 8),
  (254178, 254552, 21),
  (283727, 283841, 64),
  (327266, 327855, 12),
  (328501, 329156, 13),
  (333543, 334388, 9),
  (337511, 338148, 20),
  (338856, 339424, 21),
  (395638, 395872, 30),
  (397148, 397430, 36),
  (397927, 398196, 22),
  (402601, 402841, 37),
  (404128, 404379, 16),
  (428230, 428362, 50),
  (428781, 428917, 34),
  (479444, 479949, 22),
  (483218, 483918, 26),
  (485161, 485846, 22),
  (488920, 489830, 9)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case257 : ∀ M, 257 ≤ M → M ≤ 260 → Case M := by
  exact groupChecked (lo := 257) (hi := 260) (Q := 1000000) (W := 3300)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs257) (T := 260964)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2671) (W := 3300) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs261 : List Arc := [
  (31579, 33138, 18),
  (35501, 36842, 10),
  (55109, 55360, 64),
  (143615, 143740, 33),
  (200976, 201296, 22),
  (201755, 202050, 14),
  (202540, 202809, 44),
  (243643, 243982, 18),
  (246466, 246852, 16),
  (247389, 247858, 13),
  (248344, 248822, 9),
  (249267, 249794, 11),
  (250206, 250739, 16),
  (254112, 254484, 16),
  (284291, 284412, 50),
  (324824, 325283, 12),
  (326121, 326643, 22),
  (327334, 327919, 6),
  (332286, 333126, 9),
  (337462, 338094, 22),
  (338727, 339355, 9),
  (394935, 395144, 37),
  (397201, 397480, 22),
  (400207, 400551, 10),
  (479750, 480263, 40),
  (483468, 484169, 14),
  (485381, 486068, 17),
  (489084, 489989, 8)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case261 : ∀ M, 261 ≤ M → M ≤ 264 → Case M := by
  exact groupChecked (lo := 261) (hi := 264) (Q := 1000000) (W := 3302)
    (an := 203) (ad := 1000) (bn := 18799) (bd := 100000) (P := arcs261) (T := 247853)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2673) (W := 3302) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs265 : List Arc := [
  (31092, 32654, 18),
  (34953, 36304, 8),
  (42675, 43603, 7),
  (54258, 54552, 62),
  (166246, 166467, 16),
  (246518, 246901, 24),
  (248368, 248840, 12),
  (249278, 249797, 7),
  (251169, 251632, 11),
  (253076, 253482, 7),
  (283779, 283891, 64),
  (323723, 324121, 8),
  (327400, 327982, 17),
  (328660, 329300, 13),
  (337367, 338041, 6),
  (338664, 339223, 7),
  (339972, 340466, 18),
  (345030, 345394, 8),
  (396492, 396745, 36),
  (398719, 399039, 20),
  (400203, 400541, 9),
  (400965, 401267, 18),
  (401748, 402019, 12),
  (403242, 403508, 17),
  (428775, 428908, 40),
  (480047, 480566, 13),
  (483710, 484412, 15),
  (485594, 486283, 23),
  (487373, 488259, 12)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case265 : ∀ M, 265 ≤ M → M ≤ 268 → Case M := by
  exact groupChecked (lo := 265) (hi := 268) (Q := 1000000) (W := 3502)
    (an := 51) (ad := 250) (bn := 18399) (bd := 100000) (P := arcs265) (T := 222771)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2835) (W := 3502) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs269 : List Arc := [
  (26817, 28587, 2),
  (30619, 32184, 11),
  (34421, 35781, 10),
  (38223, 39379, 10),
  (53433, 53767, 64),
  (166867, 167081, 20),
  (197273, 197518, 19),
  (247465, 247922, 13),
  (248391, 248857, 27),
  (253029, 253432, 26),
  (285913, 286041, 47),
  (323931, 324329, 11),
  (326278, 326796, 20),
  (327528, 328103, 22),
  (328710, 329346, 8),
  (331125, 331876, 8),
  (394353, 394538, 27),
  (396556, 396806, 24),
  (398742, 399039, 15),
  (399470, 399801, 14),
  (401715, 401983, 26),
  (402454, 402688, 15),
  (480335, 480861, 16),
  (483945, 484649, 19),
  (485801, 486491, 19),
  (489398, 490294, 12)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case269 : ∀ M, 269 ≤ M → M ≤ 272 → Case M := by
  exact groupChecked (lo := 269) (hi := 272) (Q := 1000000) (W := 3479)
    (an := 41) (ad := 200) (bn := 17999) (bd := 100000) (P := arcs269) (T := 225943)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2817) (W := 3479) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs273 : List Arc := [
  (26415, 28182, 4),
  (30160, 31728, 16),
  (33905, 35274, 21),
  (52632, 53004, 64),
  (56377, 56550, 35),
  (197322, 197564, 25),
  (198032, 198304, 26),
  (243917, 244249, 42),
  (246617, 246993, 16),
  (248414, 248874, 27),
  (250197, 250707, 11),
  (252984, 253383, 23),
  (285389, 285521, 54),
  (326428, 326941, 21),
  (327590, 328161, 16),
  (328760, 329390, 13),
  (332331, 333136, 15),
  (337276, 337890, 16),
  (339749, 340238, 14),
  (395873, 396101, 52),
  (397350, 397573, 22),
  (398039, 398329, 30),
  (400947, 401245, 24),
  (480615, 481146, 37),
  (484174, 484878, 17),
  (486003, 486694, 20),
  (489549, 490439, 15)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case273 : ∀ M, 273 ≤ M → M ≤ 276 → Case M := by
  exact groupChecked (lo := 273) (hi := 276) (Q := 1000000) (W := 3260)
    (an := 51) (ad := 250) (bn := 18399) (bd := 100000) (P := arcs273) (T := 306428)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2639) (W := 3260) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs277 : List Arc := [
  (26025, 27788, 3),
  (29715, 31284, 16),
  (33405, 34781, 14),
  (55545, 55760, 64),
  (201658, 201941, 33),
  (203828, 204040, 43),
  (244003, 244333, 23),
  (244940, 245228, 19),
  (247536, 247983, 11),
  (248436, 248891, 9),
  (250194, 250697, 22),
  (251117, 251564, 15),
  (252941, 253335, 14),
  (325359, 325814, 15),
  (327651, 328219, 17),
  (331172, 331909, 11),
  (332352, 333140, 8),
  (338429, 338976, 13),
  (340853, 341363, 21),
  (395946, 396172, 55),
  (397350, 397618, 34),
  (480887, 481424, 38),
  (482702, 483200, 14),
  (484396, 485100, 14),
  (486199, 486890, 15)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case277 : ∀ M, 277 ≤ M → M ≤ 280 → Case M := by
  exact groupChecked (lo := 277) (hi := 280) (Q := 1000000) (W := 3104)
    (an := 203) (ad := 1000) (bn := 18799) (bd := 100000) (P := arcs277) (T := 245087)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2513) (W := 3104) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs281 : List Arc := [
  (29283, 30852, 6),
  (32919, 34301, 15),
  (40192, 41197, 6),
  (54737, 54990, 64),
  (195989, 196172, 20),
  (196734, 196943, 37),
  (244086, 244414, 16),
  (246711, 247081, 8),
  (247571, 248012, 16),
  (248458, 248907, 9),
  (250191, 250687, 19),
  (284396, 284510, 31),
  (285397, 285526, 39),
  (324320, 324719, 8),
  (326572, 327081, 16),
  (327768, 328329, 24),
  (331216, 331939, 6),
  (334737, 335458, 4),
  (339541, 340095, 5),
  (397396, 397660, 23),
  (401623, 401913, 17),
  (402365, 402595, 15),
  (403068, 403266, 33),
  (481151, 481693, 13),
  (482941, 483444, 13),
  (484612, 485316, 22),
  (486389, 487081, 10),
  (488072, 488939, 3)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case281 : ∀ M, 281 ≤ M → M ≤ 284 → Case M := by
  exact groupChecked (lo := 281) (hi := 284) (Q := 1000000) (W := 3418)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs281) (T := 195425)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2767) (W := 3418) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs285 : List Arc := [
  (28863, 30433, 8),
  (32447, 33834, 18),
  (39616, 40637, 4),
  (53953, 54242, 64),
  (199494, 199812, 12),
  (201600, 201874, 27),
  (203035, 203266, 27),
  (244168, 244494, 23),
  (246756, 247123, 11),
  (248479, 248923, 17),
  (251085, 251521, 13),
  (251960, 252380, 22),
  (283920, 284025, 52),
  (284905, 285025, 44),
  (325523, 325976, 18),
  (326710, 327214, 26),
  (327825, 328383, 13),
  (328948, 329560, 5),
  (332373, 333144, 8),
  (338266, 338860, 8),
  (395370, 395573, 39),
  (396734, 396976, 48),
  (398807, 399107, 16),
  (401623, 401880, 17),
  (481409, 481954, 26),
  (484822, 485526, 22),
  (486574, 487266, 7)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case285 : ∀ M, 285 ≤ M → M ≤ 288 → Case M := by
  exact groupChecked (lo := 285) (hi := 288) (Q := 1000000) (W := 3670)
    (an := 203) (ad := 1000) (bn := 18799) (bd := 100000) (P := arcs285) (T := 227984)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2971) (W := 3670) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs289 : List Arc := [
  (28455, 30024, 8),
  (31989, 33380, 21),
  (39056, 40091, 9),
  (53190, 53514, 64),
  (200185, 200501, 33),
  (202274, 202524, 19),
  (244247, 244571, 16),
  (248499, 248938, 31),
  (251070, 251501, 22),
  (252817, 253200, 29),
  (284427, 284539, 45),
  (325680, 326131, 21),
  (326777, 327279, 23),
  (327881, 328435, 16),
  (329036, 329639, 8),
  (334693, 335393, 5),
  (338214, 338749, 12),
  (394737, 394920, 25),
  (396789, 397029, 48),
  (401594, 401849, 22),
  (403013, 403211, 29),
  (481659, 482209, 34),
  (483399, 483912, 14),
  (485026, 485730, 25),
  (488393, 489251, 4)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case289 : ∀ M, 289 ≤ M → M ≤ 292 → Case M := by
  exact groupChecked (lo := 289) (hi := 292) (Q := 1000000) (W := 3624)
    (an := 41) (ad := 200) (bn := 17999) (bd := 100000) (P := arcs289) (T := 250400)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2934) (W := 3624) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs293 : List Arc := [
  (31543, 32938, 16),
  (35027, 36249, 6),
  (38511, 39560, 13),
  (52449, 52805, 37),
  (55933, 56117, 64),
  (202931, 203157, 44),
  (244324, 244646, 34),
  (245208, 245492, 13),
  (246843, 247203, 20),
  (248519, 248952, 13),
  (249345, 249817, 8),
  (250183, 250660, 14),
  (252778, 253157, 15),
  (283962, 284066, 48),
  (326843, 327342, 13),
  (327989, 328537, 22),
  (330176, 330827, 6),
  (333517, 334262, 12),
  (336989, 337574, 7),
  (338163, 338695, 14),
  (396150, 396370, 48),
  (398170, 398444, 16),
  (401567, 401818, 46),
  (428755, 428876, 50),
  (481903, 482456, 22),
  (483618, 484137, 17),
  (485225, 485928, 38)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case293 : ∀ M, 293 ≤ M → M ≤ 296 → Case M := by
  exact groupChecked (lo := 293) (hi := 296) (Q := 1000000) (W := 3520)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs293) (T := 249956)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2850) (W := 3520) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs297 : List Arc := [
  (31109, 32507, 12),
  (34546, 35775, 10),
  (37982, 39043, 12),
  (55164, 55383, 64),
  (198850, 199131, 21),
  (201545, 201812, 22),
  (203569, 203774, 41),
  (244399, 244718, 25),
  (245271, 245554, 20),
  (246884, 247241, 17),
  (250181, 250651, 12),
  (251040, 251461, 25),
  (285894, 286011, 34),
  (326970, 327465, 8),
  (329121, 329716, 12),
  (330238, 330878, 6),
  (334651, 335353, 8),
  (338064, 338642, 11),
  (340388, 340811, 11),
  (396214, 396431, 35),
  (397526, 397780, 20),
  (401540, 401788, 18),
  (482140, 482696, 20),
  (483833, 484355, 14),
  (485419, 486121, 28),
  (490369, 491228, 4)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case297 : ∀ M, 297 ≤ M → M ≤ 300 → Case M := by
  exact groupChecked (lo := 297) (hi := 300) (Q := 1000000) (W := 3480)
    (an := 203) (ad := 1000) (bn := 18799) (bd := 100000) (P := arcs297) (T := 206067)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2817) (W := 3480) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs301 : List Arc := [
  (30687, 32088, 14),
  (34077, 35314, 6),
  (37467, 38539, 13),
  (54416, 54668, 64),
  (196251, 196431, 20),
  (199519, 199821, 27),
  (200845, 201127, 14),
  (244472, 244789, 26),
  (245332, 245614, 17),
  (246925, 247279, 15),
  (250178, 250642, 16),
  (251026, 251443, 16),
  (255211, 255493, 9),
  (285419, 285539, 33),
  (324847, 325245, 10),
  (328093, 328635, 7),
  (329203, 329789, 11),
  (334638, 335314, 15),
  (338016, 338539, 14),
  (340245, 340738, 5),
  (395597, 395796, 28),
  (397566, 397817, 17),
  (398865, 399152, 15),
  (403569, 403737, 18),
  (479135, 479551, 18),
  (482371, 482930, 19),
  (484041, 484567, 8),
  (485608, 486308, 21),
  (490493, 491347, 4)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case301 : ∀ M, 301 ≤ M → M ≤ 304 → Case M := by
  exact groupChecked (lo := 301) (hi := 304) (Q := 1000000) (W := 3296)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs301) (T := 203490)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2668) (W := 3296) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs305 : List Arc := [
  (30277, 31679, 14),
  (33621, 34864, 5),
  (36966, 38048, 14),
  (53688, 53972, 64),
  (197620, 197846, 25),
  (198252, 198501, 14),
  (199527, 199824, 11),
  (200176, 200469, 12),
  (202833, 203056, 14),
  (244543, 244858, 27),
  (246964, 247315, 26),
  (247758, 248170, 9),
  (248576, 248994, 26),
  (252667, 253036, 17),
  (285890, 286004, 45),
  (325009, 325406, 9),
  (326047, 326491, 13),
  (327092, 327583, 14),
  (328194, 328728, 17),
  (334625, 335295, 4),
  (336843, 337412, 5),
  (339046, 339574, 6),
  (395668, 395865, 35),
  (396944, 397176, 25),
  (400837, 401106, 12),
  (479402, 479824, 18),
  (482597, 483157, 22),
  (484245, 484773, 6),
  (485792, 486491, 26)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case305 : ∀ M, 305 ≤ M → M ≤ 308 → Case M := by
  exact groupChecked (lo := 305) (hi := 308) (Q := 1000000) (W := 3712)
    (an := 51) (ad := 250) (bn := 18399) (bd := 100000) (P := arcs305) (T := 212989)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 3005) (W := 3712) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs309 : List Arc := [
  (29877, 31281, 17),
  (33178, 34425, 13),
  (36478, 37570, 16),
  (52979, 53293, 64),
  (56280, 56438, 49),
  (200173, 200469, 22),
  (201494, 201726, 23),
  (202126, 202365, 25),
  (244612, 244926, 15),
  (248594, 249007, 34),
  (250174, 250626, 11),
  (252632, 252998, 36),
  (253463, 253801, 14),
  (255074, 255354, 23),
  (324065, 324417, 15),
  (326116, 326558, 23),
  (327210, 327696, 23),
  (329281, 329859, 14),
  (333508, 334218, 6),
  (337878, 338441, 16),
  (338989, 339457, 16),
  (396993, 397222, 55),
  (398257, 398520, 35),
  (401489, 401732, 20),
  (482816, 483379, 35),
  (484443, 484974, 13),
  (485971, 486668, 35)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case309 : ∀ M, 309 ≤ M → M ≤ 312 → Case M := by
  exact groupChecked (lo := 309) (hi := 312) (Q := 1000000) (W := 3303)
    (an := 203) (ad := 1000) (bn := 18799) (bd := 100000) (P := arcs309) (T := 284419)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2673) (W := 3303) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs313 : List Arc := [
  (29488, 30892, 7),
  (32745, 33998, 3),
  (36003, 37103, 12),
  (42517, 43314, 7),
  (55547, 55737, 64),
  (198279, 198525, 31),
  (202742, 202960, 28),
  (204054, 204237, 14),
  (244680, 244991, 16),
  (247040, 247385, 8),
  (249386, 249829, 11),
  (250171, 250618, 10),
  (250986, 251389, 5),
  (253418, 253753, 8),
  (255009, 255287, 20),
  (284078, 284176, 30),
  (326251, 326690, 12),
  (328290, 328818, 9),
  (329356, 329926, 7),
  (331415, 332076, 5),
  (334587, 335240, 4),
  (337834, 338345, 16),
  (339977, 340460, 7),
  (395150, 395329, 14),
  (396392, 396604, 22),
  (399537, 399830, 14),
  (479915, 480348, 9),
  (483031, 483595, 23),
  (484636, 485170, 9),
  (486146, 486842, 16)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case313 : ∀ M, 313 ≤ M → M ≤ 316 → Case M := by
  exact groupChecked (lo := 313) (hi := 316) (Q := 1000000) (W := 3393)
    (an := 201) (ad := 1000) (bn := 19599) (bd := 100000) (P := arcs313) (T := 166659)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2746) (W := 3393) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs317 : List Arc := [
  (29109, 30513, 6),
  (32324, 33580, 9),
  (35540, 36648, 7),
  (38755, 39715, 7),
  (54832, 55053, 64),
  (166836, 167019, 15),
  (199548, 199832, 13),
  (203342, 203541, 17),
  (244745, 245055, 22),
  (248628, 249033, 8),
  (250169, 250611, 12),
  (250974, 251372, 13),
  (251760, 252145, 9),
  (253374, 253707, 16),
  (324237, 324589, 8),
  (327323, 327805, 9),
  (328383, 328905, 18),
  (331450, 332100, 6),
  (336708, 337261, 6),
  (337790, 338299, 7),
  (338827, 339343, 14),
  (396448, 396658, 28),
  (397679, 397921, 25),
  (398311, 398544, 16),
  (480162, 480600, 15),
  (483239, 483805, 16),
  (484825, 485361, 11),
  (486316, 487010, 19)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case317 : ∀ M, 317 ≤ M → M ≤ 320 → Case M := by
  exact groupChecked (lo := 317) (hi := 320) (Q := 1000000) (W := 3565)
    (an := 51) (ad := 250) (bn := 18399) (bd := 100000) (P := arcs317) (T := 172420)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2886) (W := 3565) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs321 : List Arc := [
  (28739, 30143, 7),
  (31914, 33173, 6),
  (35088, 36204, 2),
  (38263, 39234, 5),
  (41437, 42264, 13),
  (54136, 54385, 64),
  (197130, 197327, 23),
  (202699, 202870, 29),
  (244810, 245117, 26),
  (247868, 248262, 5),
  (248645, 249045, 21),
  (250167, 250603, 11),
  (251738, 252119, 12),
  (252532, 252888, 6),
  (327433, 327909, 19),
  (328428, 328947, 7),
  (329429, 329991, 10),
  (336676, 337226, 4),
  (337706, 338254, 8),
  (338775, 339234, 13),
  (395867, 396060, 28),
  (397715, 397954, 25),
  (400168, 400450, 16),
  (402682, 402870, 17),
  (403342, 403508, 13),
  (480404, 480846, 19),
  (483443, 484010, 21),
  (485008, 485547, 15),
  (486483, 487175, 11)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case321 : ∀ M, 321 ≤ M → M ≤ 324 → Case M := by
  exact groupChecked (lo := 321) (hi := 324) (Q := 1000000) (W := 3425)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs321) (T := 178597)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2772) (W := 3425) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs325 : List Arc := [
  (28379, 29782, 7),
  (34648, 35770, 15),
  (40918, 41758, 7),
  (53457, 53734, 64),
  (199555, 199835, 14),
  (200165, 200441, 23),
  (201402, 201648, 13),
  (202657, 202870, 11),
  (244872, 245178, 31),
  (245667, 245941, 11),
  (247894, 248283, 8),
  (248661, 249057, 23),
  (250949, 251339, 12),
  (253290, 253617, 9),
  (285878, 285986, 35),
  (323511, 323823, 9),
  (325460, 325853, 6),
  (327486, 327960, 19),
  (328472, 328988, 12),
  (329499, 330054, 6),
  (331484, 332123, 6),
  (334540, 335171, 5),
  (336613, 337190, 4),
  (337665, 338165, 12),
  (395930, 396121, 44),
  (397130, 397352, 30),
  (401419, 401653, 27),
  (480639, 481085, 26),
  (483642, 484210, 27),
  (485188, 485728, 19)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case325 : ∀ M, 325 ≤ M → M ≤ 328 → Case M := by
  exact groupChecked (lo := 325) (hi := 328) (Q := 1000000) (W := 3592)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs325) (T := 199756)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2908) (W := 3592) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs329 : List Arc := [
  (28027, 29430, 3),
  (31123, 32388, 3),
  (34219, 35347, 18),
  (37315, 38305, 14),
  (40411, 41264, 3),
  (52795, 53098, 62),
  (55891, 56057, 64),
  (197763, 197979, 21),
  (248677, 249068, 23),
  (250163, 250589, 14),
  (250937, 251323, 7),
  (252470, 252819, 14),
  (253249, 253574, 21),
  (254763, 255036, 12),
  (327538, 328010, 29),
  (328559, 329068, 22),
  (334529, 335155, 11),
  (338624, 339129, 7),
  (395368, 395544, 47),
  (397173, 397392, 40),
  (398362, 398611, 21),
  (400162, 400437, 16),
  (401398, 401629, 27),
  (480869, 481319, 17),
  (483836, 484405, 25),
  (485363, 485905, 24),
  (488322, 489001, 8),
  (489771, 490578, 6)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case329 : ∀ M, 329 ≤ M → M ≤ 332 → Case M := by
  exact groupChecked (lo := 329) (hi := 332) (Q := 1000000) (W := 3457)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs329) (T := 224681)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2798) (W := 3457) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs333 : List Arc := [
  (30742, 32009, 9),
  (33801, 34933, 13),
  (36859, 37857, 6),
  (39917, 40781, 9),
  (55207, 55401, 64),
  (202576, 202786, 18),
  (244994, 245295, 30),
  (247214, 247545, 15),
  (250161, 250582, 8),
  (250926, 251308, 14),
  (251675, 252045, 8),
  (252440, 252786, 8),
  (253210, 253532, 32),
  (326626, 327056, 5),
  (327640, 328107, 21),
  (335527, 336103, 7),
  (337546, 338080, 11),
  (338576, 339027, 20),
  (339611, 340021, 10),
  (395436, 395611, 35),
  (396606, 396810, 31),
  (397815, 398016, 18),
  (398386, 398632, 17),
  (399564, 399840, 10),
  (400160, 400430, 31),
  (481093, 481546, 28),
  (484026, 484595, 19),
  (485535, 486077, 26)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case333 : ∀ M, 333 ≤ M → M ≤ 336 → Case M := by
  exact groupChecked (lo := 333) (hi := 336) (Q := 1000000) (W := 3374)
    (an := 201) (ad := 1000) (bn := 19599) (bd := 100000) (P := arcs333) (T := 198771)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2731) (W := 3374) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs337 : List Arc := [
  (27350, 28749, 4),
  (30371, 31639, 13),
  (33392, 34529, 7),
  (39434, 40310, 7),
  (54540, 54761, 64),
  (143014, 143120, 30),
  (198985, 199236, 11),
  (245052, 245351, 10),
  (247247, 247575, 16),
  (247967, 248345, 6),
  (250159, 250575, 7),
  (250915, 251292, 20),
  (253171, 253490, 33),
  (325735, 326124, 11),
  (334496, 335108, 6),
  (337508, 337998, 13),
  (338528, 338977, 21),
  (339498, 339963, 9),
  (340520, 340888, 13),
  (396655, 396857, 38),
  (397815, 398046, 31),
  (398997, 399241, 21),
  (399571, 399842, 15),
  (403143, 403354, 16),
  (481312, 481769, 24),
  (482812, 483224, 19),
  (484211, 484781, 15),
  (485702, 486245, 12),
  (490008, 490805, 4)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case337 : ∀ M, 337 ≤ M → M ≤ 340 → Case M := by
  exact groupChecked (lo := 337) (hi := 340) (Q := 1000000) (W := 3439)
    (an := 201) (ad := 1000) (bn := 19599) (bd := 100000) (P := arcs337) (T := 184912)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2784) (W := 3439) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs341 : List Arc := [
  (30008, 31278, 6),
  (32993, 34135, 20),
  (38964, 39849, 9),
  (53889, 54135, 64),
  (201937, 202160, 15),
  (245109, 245406, 34),
  (246570, 246867, 9),
  (248722, 249101, 13),
  (250157, 250568, 17),
  (250904, 251278, 8),
  (252382, 252722, 7),
  (253133, 253450, 23),
  (324864, 325216, 9),
  (326799, 327224, 16),
  (327738, 328201, 17),
  (328722, 329220, 13),
  (332530, 333176, 4),
  (334486, 335092, 5),
  (340456, 340823, 18),
  (396106, 396293, 41),
  (397847, 398074, 42),
  (398997, 399252, 15),
  (403143, 403306, 36),
  (481527, 481986, 27),
  (484392, 484962, 26),
  (485865, 486410, 22)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case341 : ∀ M, 341 ≤ M → M ≤ 344 → Case M := by
  exact groupChecked (lo := 341) (hi := 344) (Q := 1000000) (W := 3674)
    (an := 203) (ad := 1000) (bn := 18799) (bd := 100000) (P := arcs341) (T := 197492)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2974) (W := 3674) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs345 : List Arc := [
  (26704, 28099, 3),
  (29654, 30924, 6),
  (32604, 33749, 15),
  (38504, 39399, 11),
  (53253, 53523, 64),
  (197889, 198097, 16),
  (198450, 198676, 19),
  (202501, 202706, 12),
  (245165, 245460, 28),
  (245912, 246179, 15),
  (248737, 249112, 28),
  (249441, 249845, 8),
  (250155, 250562, 7),
  (255287, 255532, 25),
  (327833, 328291, 22),
  (328761, 329256, 11),
  (330658, 331223, 6),
  (332536, 333178, 10),
  (340331, 340759, 13),
  (396162, 396348, 54),
  (397294, 397506, 31),
  (397877, 398074, 20),
  (398454, 398672, 13),
  (403096, 403259, 13),
  (481736, 482198, 24),
  (484569, 485139, 24),
  (486025, 486570, 23)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case345 : ∀ M, 345 ≤ M → M ≤ 348 → Case M := by
  exact groupChecked (lo := 345) (hi := 348) (Q := 1000000) (W := 3586)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs345) (T := 194865)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2903) (W := 3586) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs349 : List Arc := [
  (26393, 27785, 3),
  (29308, 30579, 6),
  (32224, 33372, 16),
  (38055, 38959, 8),
  (52632, 52925, 55),
  (55548, 55718, 25),
  (246647, 246940, 12),
  (248751, 249122, 24),
  (250153, 250555, 9),
  (252327, 252661, 11),
  (253060, 253372, 8),
  (254488, 254754, 19),
  (255226, 255470, 22),
  (325991, 326377, 13),
  (326963, 327383, 16),
  (327879, 328335, 11),
  (328800, 329292, 7),
  (331609, 332208, 5),
  (332550, 333180, 7),
  (334456, 335048, 7),
  (338346, 338788, 8),
  (339283, 339739, 7),
  (395629, 395801, 64),
  (397332, 397542, 32),
  (400153, 400412, 26),
  (481941, 482405, 21),
  (483388, 483811, 10),
  (484742, 485312, 19),
  (486181, 486727, 19),
  (490344, 491126, 4)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case349 : ∀ M, 349 ≤ M → M ≤ 352 → Case M := by
  exact groupChecked (lo := 349) (hi := 352) (Q := 1000000) (W := 3305)
    (an := 201) (ad := 1000) (bn := 19599) (bd := 100000) (P := arcs349) (T := 191640)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2675) (W := 3305) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs353 : List Arc := [
  (31852, 33003, 11),
  (34734, 35766, 5),
  (37616, 38528, 13),
  (54907, 55103, 64),
  (203590, 203763, 24),
  (245272, 245563, 29),
  (250152, 250549, 21),
  (250873, 251235, 7),
  (251579, 251931, 11),
  (253025, 253335, 17),
  (254437, 254701, 8),
  (326113, 326496, 15),
  (327924, 328378, 17),
  (330702, 331260, 10),
  (331638, 332227, 6),
  (338260, 338742, 14),
  (395690, 395861, 33),
  (396796, 396992, 23),
  (397936, 398129, 17),
  (398476, 398710, 15),
  (399589, 399849, 20),
  (479371, 479733, 8),
  (482141, 482607, 23),
  (484911, 485480, 16),
  (486334, 486880, 16)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case353 : ∀ M, 353 ≤ M → M ≤ 356 → Case M := by
  exact groupChecked (lo := 353) (hi := 356) (Q := 1000000) (W := 3553)
    (an := 201) (ad := 1000) (bn := 19599) (bd := 100000) (P := arcs353) (T := 159858)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2876) (W := 3553) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs357 : List Arc := [
  (28640, 29910, 3),
  (31489, 32643, 9),
  (34338, 35375, 10),
  (37187, 38107, 15),
  (54282, 54501, 64),
  (166351, 166517, 17),
  (199598, 199851, 11),
  (200149, 200404, 20),
  (201283, 201512, 21),
  (202966, 203152, 17),
  (245325, 245614, 20),
  (248079, 248438, 17),
  (250150, 250543, 14),
  (250863, 251222, 15),
  (252991, 253298, 30),
  (254386, 254650, 21),
  (324321, 324636, 12),
  (327068, 327485, 9),
  (328013, 328462, 21),
  (333484, 334102, 7),
  (337260, 337767, 8),
  (340093, 340514, 17),
  (396840, 397034, 49),
  (397936, 398156, 31),
  (399595, 399851, 9),
  (479597, 479964, 10),
  (482336, 482805, 14),
  (483751, 484180, 20),
  (485076, 485645, 29),
  (486483, 487029, 9)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case357 : ∀ M, 357 ≤ M → M ≤ 360 → Case M := by
  exact groupChecked (lo := 357) (hi := 360) (Q := 1000000) (W := 3683)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs357) (T := 199944)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2981) (W := 3683) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs361 : List Arc := [
  (31135, 32290, 10),
  (33952, 34992, 10),
  (36768, 37695, 11),
  (39585, 40398, 11),
  (53670, 53911, 64),
  (199598, 199851, 16),
  (200149, 200399, 13),
  (201829, 202041, 36),
  (245376, 245663, 38),
  (246089, 246351, 17),
  (246756, 247043, 11),
  (250148, 250537, 26),
  (250853, 251209, 8),
  (252957, 253262, 20),
  (326230, 326612, 23),
  (328056, 328503, 15),
  (334418, 334992, 7),
  (335360, 335900, 10),
  (339084, 339530, 8),
  (340994, 341320, 18),
  (341885, 342248, 13),
  (396319, 396501, 48),
  (397964, 398182, 37),
  (402966, 403126, 25),
  (482528, 482998, 19),
  (483927, 484358, 21),
  (485238, 485807, 37)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case361 : ∀ M, 361 ≤ M → M ≤ 364 → Case M := by
  exact groupChecked (lo := 361) (hi := 364) (Q := 1000000) (W := 3690)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs361) (T := 207923)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2987) (W := 3690) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs365 : List Arc := [
  (30788, 31944, 15),
  (33573, 34618, 10),
  (36359, 37292, 11),
  (39144, 39966, 6),
  (53072, 53335, 64),
  (199603, 199853, 26),
  (201247, 201471, 12),
  (245425, 245710, 23),
  (246131, 246391, 9),
  (246790, 247076, 13),
  (250147, 250531, 16),
  (251527, 251869, 11),
  (252924, 253227, 23),
  (254290, 254550, 17),
  (254994, 255234, 24),
  (327219, 327631, 13),
  (328099, 328544, 21),
  (329018, 329494, 21),
  (331692, 332264, 7),
  (338096, 338568, 11),
  (339036, 339431, 14),
  (396369, 396549, 42),
  (397440, 397644, 34),
  (398537, 398746, 16),
  (401808, 402003, 23),
  (402924, 403084, 24),
  (480034, 480409, 20),
  (482715, 483187, 24),
  (484098, 484533, 13),
  (485396, 485964, 30),
  (489446, 490104, 3)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case365 : ∀ M, 365 ≤ M → M ≤ 368 → Case M := by
  exact groupChecked (lo := 365) (hi := 368) (Q := 1000000) (W := 3509)
    (an := 201) (ad := 1000) (bn := 19599) (bd := 100000) (P := arcs365) (T := 217758)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2841) (W := 3509) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs369 : List Arc := [
  (30449, 31606, 12),
  (33203, 34252, 14),
  (35958, 36897, 4),
  (38713, 39543, 10),
  (55242, 55416, 64),
  (201779, 201987, 42),
  (202884, 203067, 18),
  (245474, 245757, 26),
  (248817, 249170, 17),
  (250145, 250526, 13),
  (251510, 251849, 9),
  (252892, 253192, 38),
  (254243, 254502, 8),
  (254939, 255179, 29),
  (327268, 327678, 20),
  (328182, 328622, 16),
  (336234, 336730, 14),
  (337131, 337625, 6),
  (338057, 338485, 25),
  (339871, 340285, 8),
  (395863, 396031, 21),
  (397474, 397676, 26),
  (398537, 398763, 25),
  (400145, 400390, 38),
  (403414, 403602, 27),
  (480246, 480624, 10),
  (482899, 483371, 24),
  (484267, 484703, 14),
  (485551, 486119, 34)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case369 : ∀ M, 369 ≤ M → M ≤ 372 → Case M := by
  exact groupChecked (lo := 369) (hi := 372) (Q := 1000000) (W := 3665)
    (an := 201) (ad := 1000) (bn := 19599) (bd := 100000) (P := arcs369) (T := 214087)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2967) (W := 3665) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs373 : List Arc := [
  (27392, 28658, 7),
  (30117, 31275, 8),
  (32841, 33893, 8),
  (35566, 36511, 6),
  (38291, 39129, 10),
  (54640, 54836, 64),
  (199614, 199857, 22),
  (202299, 202493, 14),
  (203395, 203564, 36),
  (245522, 245803, 23),
  (248160, 248506, 21),
  (248829, 249179, 21),
  (250144, 250520, 20),
  (252861, 253159, 16),
  (254197, 254455, 8),
  (254886, 255124, 10),
  (326455, 326832, 20),
  (328223, 328661, 17),
  (334383, 334940, 4),
  (338019, 338444, 22),
  (338897, 339335, 11),
  (339817, 340176, 14),
  (395918, 396084, 30),
  (396965, 397155, 48),
  (398556, 398779, 9),
  (399611, 399857, 15),
  (401760, 401977, 16),
  (480454, 480835, 22),
  (481814, 482145, 6),
  (483078, 483552, 25),
  (484431, 484870, 6),
  (485703, 486270, 28)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case373 : ∀ M, 373 ≤ M → M ≤ 376 → Case M := by
  exact groupChecked (lo := 373) (hi := 376) (Q := 1000000) (W := 3662)
    (an := 201) (ad := 1000) (bn := 19599) (bd := 100000) (P := arcs373) (T := 205498)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2965) (W := 3662) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs377 : List Arc := [
  (27097, 28361, 8),
  (29792, 30951, 10),
  (32487, 33542, 11),
  (35183, 36133, 4),
  (37878, 38723, 4),
  (54051, 54267, 64),
  (199619, 199859, 15),
  (201214, 201432, 21),
  (250142, 250515, 21),
  (250816, 251158, 17),
  (251478, 251811, 14),
  (252830, 253126, 39),
  (254152, 254408, 8),
  (254833, 255071, 22),
  (325658, 326003, 6),
  (326562, 326936, 13),
  (327410, 327815, 10),
  (328263, 328699, 15),
  (329152, 329617, 8),
  (337943, 338404, 15),
  (338852, 339241, 10),
  (339765, 340123, 16),
  (397005, 397192, 47),
  (398044, 398254, 40),
  (399616, 399859, 13),
  (402808, 403003, 24),
  (480657, 481041, 27),
  (483254, 483729, 26),
  (484593, 485033, 11),
  (485851, 486417, 20)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case377 : ∀ M, 377 ≤ M → M ≤ 380 → Case M := by
  exact groupChecked (lo := 377) (hi := 380) (Q := 1000000) (W := 3725)
    (an := 101) (ad := 500) (bn := 19199) (bd := 100000) (P := arcs377) (T := 201307)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 3015) (W := 3725) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs381 : List Arc := [
  (26808, 28070, 4),
  (29474, 30634, 9),
  (32141, 33198, 13),
  (34808, 35762, 15),
  (53474, 53711, 64),
  (200141, 200378, 32),
  (201732, 201936, 27),
  (203306, 203472, 24),
  (244982, 245192, 20),
  (245615, 245892, 10),
  (246289, 246544, 14),
  (248199, 248538, 16),
  (248853, 249197, 9),
  (249493, 249860, 13),
  (252800, 253093, 39),
  (254782, 255018, 39),
  (327456, 327859, 14),
  (328341, 328772, 30),
  (334358, 334915, 8),
  (337010, 337493, 11),
  (337906, 338326, 13),
  (338808, 339196, 14),
  (395485, 395639, 27),
  (398069, 398278, 36),
  (399621, 399859, 23),
  (403833, 404008, 17),
  (480856, 481243, 34),
  (483426, 483902, 27),
  (484751, 485192, 11),
  (485997, 486562, 24)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case381 : ∀ M, 381 ≤ M → M ≤ 384 → Case M := by
  exact groupChecked (lo := 381) (hi := 384) (Q := 1000000) (W := 3492)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs381) (T := 224030)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2827) (W := 3492) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs385 : List Arc := [
  (26525, 27785, 2),
  (29163, 30323, 6),
  (31802, 32861, 9),
  (34440, 35399, 16),
  (37079, 37937, 5),
  (39717, 40475, 5),
  (52910, 53165, 64),
  (202238, 202429, 28),
  (203793, 203947, 21),
  (245659, 245935, 14),
  (246327, 246581, 25),
  (246954, 247229, 17),
  (248865, 249205, 20),
  (251447, 251774, 17),
  (252771, 253062, 18),
  (254732, 254967, 35),
  (327545, 327945, 10),
  (328379, 328808, 17),
  (329216, 329676, 5),
  (334350, 334891, 10),
  (337870, 338288, 31),
  (338721, 339151, 12),
  (339613, 339967, 9),
  (396555, 396729, 30),
  (397571, 397767, 36),
  (399112, 399340, 30),
  (400139, 400375, 17),
  (481050, 481440, 21),
  (483595, 484072, 27),
  (484906, 485349, 17),
  (486140, 486703, 25)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case385 : ∀ M, 385 ≤ M → M ≤ 388 → Case M := by
  exact groupChecked (lo := 385) (hi := 388) (Q := 1000000) (W := 3435)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs385) (T := 214158)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2780) (W := 3435) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs389 : List Arc := [
  (26248, 27505, 4),
  (28859, 30018, 3),
  (31470, 32531, 11),
  (34080, 35043, 7),
  (36691, 37556, 3),
  (39302, 40068, 13),
  (54968, 55144, 64),
  (201687, 201887, 45),
  (202735, 202912, 31),
  (245703, 245977, 28),
  (248876, 249213, 27),
  (251432, 251756, 15),
  (252742, 253031, 35),
  (254683, 254917, 29),
  (328416, 328844, 28),
  (333471, 334038, 7),
  (337800, 338250, 18),
  (338679, 339063, 19),
  (340397, 340776, 9),
  (396073, 396236, 39),
  (397602, 397796, 14),
  (399630, 399863, 21),
  (400137, 400371, 24),
  (403237, 403419, 14),
  (481241, 481633, 18),
  (483760, 484237, 22),
  (485057, 485502, 15),
  (486279, 486842, 26)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case389 : ∀ M, 389 ≤ M → M ≤ 392 → Case M := by
  exact groupChecked (lo := 389) (hi := 392) (Q := 1000000) (W := 3626)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs389) (T := 199506)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2935) (W := 3626) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs393 : List Arc := [
  (31144, 32207, 12),
  (33728, 34694, 16),
  (36312, 37182, 7),
  (38896, 39670, 6),
  (54400, 54595, 64),
  (199136, 199353, 24),
  (202181, 202368, 33),
  (202700, 202875, 22),
  (245746, 246018, 10),
  (247015, 247287, 12),
  (248253, 248582, 25),
  (250136, 250494, 10),
  (251418, 251739, 10),
  (252713, 253000, 34),
  (327632, 328029, 6),
  (328490, 328913, 17),
  (330977, 331484, 9),
  (337765, 338177, 18),
  (338638, 339020, 24),
  (339467, 339868, 16),
  (396122, 396284, 42),
  (397118, 397300, 34),
  (399630, 399865, 24),
  (400135, 400366, 12),
  (481429, 481823, 23),
  (483922, 484400, 18),
  (485206, 485652, 29),
  (486416, 486977, 15)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case393 : ∀ M, 393 ≤ M → M ≤ 396 → Case M := by
  exact groupChecked (lo := 393) (hi := 396) (Q := 1000000) (W := 3762)
    (an := 201) (ad := 1000) (bn := 19599) (bd := 100000) (P := arcs393) (T := 194967)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 3045) (W := 3762) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

private def arcs397 : List Arc := [
  (28268, 29427, 7),
  (30826, 31890, 10),
  (33383, 34353, 19),
  (38498, 39279, 4),
  (53844, 54057, 64),
  (200134, 200364, 19),
  (202665, 202840, 25),
  (203697, 203849, 15),
  (246436, 246685, 8),
  (248270, 248597, 15),
  (250774, 251101, 17),
  (251403, 251721, 24),
  (252686, 252971, 42),
  (254587, 254820, 13),
  (326863, 327231, 28),
  (327716, 328110, 5),
  (328526, 328947, 19),
  (332642, 333199, 3),
  (336869, 337308, 8),
  (338557, 338978, 24),
  (340289, 340610, 6),
  (397153, 397335, 53),
  (398141, 398343, 50),
  (399145, 399357, 14),
  (400645, 400859, 7),
  (402665, 402854, 17),
  (479143, 479457, 19),
  (481612, 482008, 27),
  (484081, 484559, 24),
  (485352, 485798, 15),
  (486550, 487110, 11)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case397 : ∀ M, 397 ≤ M → M ≤ 400 → Case M := by
  exact groupChecked (lo := 397) (hi := 400) (Q := 1000000) (W := 3649)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs397) (T := 205942)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highChecked (U := 2954) (W := 3649) (by decide) (by rfl) (by decide)
      (blocksChecked (by decide +kernel)) (by decide) (by decide))
    (by decide)

end RunnerProof

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro M hmin hmax
  change RunnerProof.Case M
  by_cases h228 : M ≤ 228
  ·
    by_cases h144 : M ≤ 144
    ·
      by_cases h100 : M ≤ 100
      ·
        by_cases h80 : M ≤ 80
        ·
          by_cases h68 : M ≤ 68
          ·
            by_cases h64 : M ≤ 64
            ·
              exact RunnerProof.case61 M (by omega) (by omega)
            ·
              exact RunnerProof.case65 M (by omega) (by omega)
          ·
            by_cases h72 : M ≤ 72
            ·
              exact RunnerProof.case69 M (by omega) (by omega)
            ·
              by_cases h76 : M ≤ 76
              ·
                exact RunnerProof.case73 M (by omega) (by omega)
              ·
                exact RunnerProof.case77 M (by omega) (by omega)
        ·
          by_cases h88 : M ≤ 88
          ·
            by_cases h84 : M ≤ 84
            ·
              exact RunnerProof.case81 M (by omega) (by omega)
            ·
              exact RunnerProof.case85 M (by omega) (by omega)
          ·
            by_cases h92 : M ≤ 92
            ·
              exact RunnerProof.case89 M (by omega) (by omega)
            ·
              by_cases h96 : M ≤ 96
              ·
                exact RunnerProof.case93 M (by omega) (by omega)
              ·
                exact RunnerProof.case97 M (by omega) (by omega)
      ·
        by_cases h120 : M ≤ 120
        ·
          by_cases h108 : M ≤ 108
          ·
            by_cases h104 : M ≤ 104
            ·
              exact RunnerProof.case101 M (by omega) (by omega)
            ·
              exact RunnerProof.case105 M (by omega) (by omega)
          ·
            by_cases h112 : M ≤ 112
            ·
              exact RunnerProof.case109 M (by omega) (by omega)
            ·
              by_cases h116 : M ≤ 116
              ·
                exact RunnerProof.case113 M (by omega) (by omega)
              ·
                exact RunnerProof.case117 M (by omega) (by omega)
        ·
          by_cases h132 : M ≤ 132
          ·
            by_cases h124 : M ≤ 124
            ·
              exact RunnerProof.case121 M (by omega) (by omega)
            ·
              by_cases h128 : M ≤ 128
              ·
                exact RunnerProof.case125 M (by omega) (by omega)
              ·
                exact RunnerProof.case129 M (by omega) (by omega)
          ·
            by_cases h136 : M ≤ 136
            ·
              exact RunnerProof.case133 M (by omega) (by omega)
            ·
              by_cases h140 : M ≤ 140
              ·
                exact RunnerProof.case137 M (by omega) (by omega)
              ·
                exact RunnerProof.case141 M (by omega) (by omega)
    ·
      by_cases h184 : M ≤ 184
      ·
        by_cases h164 : M ≤ 164
        ·
          by_cases h152 : M ≤ 152
          ·
            by_cases h148 : M ≤ 148
            ·
              exact RunnerProof.case145 M (by omega) (by omega)
            ·
              exact RunnerProof.case149 M (by omega) (by omega)
          ·
            by_cases h156 : M ≤ 156
            ·
              exact RunnerProof.case153 M (by omega) (by omega)
            ·
              by_cases h160 : M ≤ 160
              ·
                exact RunnerProof.case157 M (by omega) (by omega)
              ·
                exact RunnerProof.case161 M (by omega) (by omega)
        ·
          by_cases h172 : M ≤ 172
          ·
            by_cases h168 : M ≤ 168
            ·
              exact RunnerProof.case165 M (by omega) (by omega)
            ·
              exact RunnerProof.case169 M (by omega) (by omega)
          ·
            by_cases h176 : M ≤ 176
            ·
              exact RunnerProof.case173 M (by omega) (by omega)
            ·
              by_cases h180 : M ≤ 180
              ·
                exact RunnerProof.case177 M (by omega) (by omega)
              ·
                exact RunnerProof.case181 M (by omega) (by omega)
      ·
        by_cases h204 : M ≤ 204
        ·
          by_cases h192 : M ≤ 192
          ·
            by_cases h188 : M ≤ 188
            ·
              exact RunnerProof.case185 M (by omega) (by omega)
            ·
              exact RunnerProof.case189 M (by omega) (by omega)
          ·
            by_cases h196 : M ≤ 196
            ·
              exact RunnerProof.case193 M (by omega) (by omega)
            ·
              by_cases h200 : M ≤ 200
              ·
                exact RunnerProof.case197 M (by omega) (by omega)
              ·
                exact RunnerProof.case201 M (by omega) (by omega)
        ·
          by_cases h216 : M ≤ 216
          ·
            by_cases h208 : M ≤ 208
            ·
              exact RunnerProof.case205 M (by omega) (by omega)
            ·
              by_cases h212 : M ≤ 212
              ·
                exact RunnerProof.case209 M (by omega) (by omega)
              ·
                exact RunnerProof.case213 M (by omega) (by omega)
          ·
            by_cases h220 : M ≤ 220
            ·
              exact RunnerProof.case217 M (by omega) (by omega)
            ·
              by_cases h224 : M ≤ 224
              ·
                exact RunnerProof.case221 M (by omega) (by omega)
              ·
                exact RunnerProof.case225 M (by omega) (by omega)
  ·
    by_cases h312 : M ≤ 312
    ·
      by_cases h268 : M ≤ 268
      ·
        by_cases h248 : M ≤ 248
        ·
          by_cases h236 : M ≤ 236
          ·
            by_cases h232 : M ≤ 232
            ·
              exact RunnerProof.case229 M (by omega) (by omega)
            ·
              exact RunnerProof.case233 M (by omega) (by omega)
          ·
            by_cases h240 : M ≤ 240
            ·
              exact RunnerProof.case237 M (by omega) (by omega)
            ·
              by_cases h244 : M ≤ 244
              ·
                exact RunnerProof.case241 M (by omega) (by omega)
              ·
                exact RunnerProof.case245 M (by omega) (by omega)
        ·
          by_cases h256 : M ≤ 256
          ·
            by_cases h252 : M ≤ 252
            ·
              exact RunnerProof.case249 M (by omega) (by omega)
            ·
              exact RunnerProof.case253 M (by omega) (by omega)
          ·
            by_cases h260 : M ≤ 260
            ·
              exact RunnerProof.case257 M (by omega) (by omega)
            ·
              by_cases h264 : M ≤ 264
              ·
                exact RunnerProof.case261 M (by omega) (by omega)
              ·
                exact RunnerProof.case265 M (by omega) (by omega)
      ·
        by_cases h288 : M ≤ 288
        ·
          by_cases h276 : M ≤ 276
          ·
            by_cases h272 : M ≤ 272
            ·
              exact RunnerProof.case269 M (by omega) (by omega)
            ·
              exact RunnerProof.case273 M (by omega) (by omega)
          ·
            by_cases h280 : M ≤ 280
            ·
              exact RunnerProof.case277 M (by omega) (by omega)
            ·
              by_cases h284 : M ≤ 284
              ·
                exact RunnerProof.case281 M (by omega) (by omega)
              ·
                exact RunnerProof.case285 M (by omega) (by omega)
        ·
          by_cases h300 : M ≤ 300
          ·
            by_cases h292 : M ≤ 292
            ·
              exact RunnerProof.case289 M (by omega) (by omega)
            ·
              by_cases h296 : M ≤ 296
              ·
                exact RunnerProof.case293 M (by omega) (by omega)
              ·
                exact RunnerProof.case297 M (by omega) (by omega)
          ·
            by_cases h304 : M ≤ 304
            ·
              exact RunnerProof.case301 M (by omega) (by omega)
            ·
              by_cases h308 : M ≤ 308
              ·
                exact RunnerProof.case305 M (by omega) (by omega)
              ·
                exact RunnerProof.case309 M (by omega) (by omega)
    ·
      by_cases h356 : M ≤ 356
      ·
        by_cases h332 : M ≤ 332
        ·
          by_cases h320 : M ≤ 320
          ·
            by_cases h316 : M ≤ 316
            ·
              exact RunnerProof.case313 M (by omega) (by omega)
            ·
              exact RunnerProof.case317 M (by omega) (by omega)
          ·
            by_cases h324 : M ≤ 324
            ·
              exact RunnerProof.case321 M (by omega) (by omega)
            ·
              by_cases h328 : M ≤ 328
              ·
                exact RunnerProof.case325 M (by omega) (by omega)
              ·
                exact RunnerProof.case329 M (by omega) (by omega)
        ·
          by_cases h344 : M ≤ 344
          ·
            by_cases h336 : M ≤ 336
            ·
              exact RunnerProof.case333 M (by omega) (by omega)
            ·
              by_cases h340 : M ≤ 340
              ·
                exact RunnerProof.case337 M (by omega) (by omega)
              ·
                exact RunnerProof.case341 M (by omega) (by omega)
          ·
            by_cases h348 : M ≤ 348
            ·
              exact RunnerProof.case345 M (by omega) (by omega)
            ·
              by_cases h352 : M ≤ 352
              ·
                exact RunnerProof.case349 M (by omega) (by omega)
              ·
                exact RunnerProof.case353 M (by omega) (by omega)
      ·
        by_cases h376 : M ≤ 376
        ·
          by_cases h364 : M ≤ 364
          ·
            by_cases h360 : M ≤ 360
            ·
              exact RunnerProof.case357 M (by omega) (by omega)
            ·
              exact RunnerProof.case361 M (by omega) (by omega)
          ·
            by_cases h368 : M ≤ 368
            ·
              exact RunnerProof.case365 M (by omega) (by omega)
            ·
              by_cases h372 : M ≤ 372
              ·
                exact RunnerProof.case369 M (by omega) (by omega)
              ·
                exact RunnerProof.case373 M (by omega) (by omega)
        ·
          by_cases h388 : M ≤ 388
          ·
            by_cases h380 : M ≤ 380
            ·
              exact RunnerProof.case377 M (by omega) (by omega)
            ·
              by_cases h384 : M ≤ 384
              ·
                exact RunnerProof.case381 M (by omega) (by omega)
              ·
                exact RunnerProof.case385 M (by omega) (by omega)
          ·
            by_cases h392 : M ≤ 392
            ·
              exact RunnerProof.case389 M (by omega) (by omega)
            ·
              by_cases h396 : M ≤ 396
              ·
                exact RunnerProof.case393 M (by omega) (by omega)
              ·
                exact RunnerProof.case397 M (by omega) (by omega)
