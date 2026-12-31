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

private theorem bandPrefix_add_le (d c x y : ℕ) (hd : 0 < d) (hc : c ≤ d) :
    bandPrefix (x + y) d c ≤ bandPrefix x d c + bandPrefix y d c := by
  have hx := Nat.div_add_mod x d
  have hy := Nat.div_add_mod y d
  have hxr := Nat.mod_lt x hd
  have hyr := Nat.mod_lt y hd
  have hrest : bandPrefix (x % d + y % d) d c ≤ min c (x % d) + min c (y % d) := by
    by_cases h : x % d + y % d < d
    · simp only [bandPrefix, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.zero_mul, Nat.zero_add]
      omega
    · have hr : x % d + y % d - d < d := by omega
      rw [show x % d + y % d = d * 1 + (x % d + y % d - d) by omega,
        bandPrefix_shift d c 1 _ hd]
      simp only [bandPrefix, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr,
        Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      omega
  rw [show x + y = d * (x / d + y / d) + (x % d + y % d) by rw [Nat.mul_add]; omega,
    bandPrefix_shift d c _ _ hd]
  unfold bandPrefix at *
  rw [Nat.add_mul]
  omega

private theorem arcMass_le_period (Q w a b : ℕ) (hQ : 0 < Q) :
    arcMass Q w a b ≤ bandPrefix (19 * w * (b - a)) (19 * Q) (2 * Q) := by
  by_cases hab : a ≤ b
  · have hsum : 19 * w * b + Q = (19 * w * a + Q) + 19 * w * (b - a) := by
      rw [Nat.mul_sub_left_distrib]
      have := Nat.mul_le_mul_left (19 * w) hab
      omega
    unfold arcMass
    rw [hsum]
    have h := bandPrefix_add_le (19 * Q) (2 * Q) (19 * w * a + Q)
      (19 * w * (b - a)) (by omega) (by omega)
    omega
  · unfold arcMass
    have h := bandPrefix_mono (19 * Q) (2 * Q)
      (show 19 * w * b + Q ≤ 19 * w * a + Q from Nat.add_le_add_right
        (Nat.mul_le_mul_left (19 * w) (by omega)) Q)
    rw [Nat.sub_eq_zero_of_le h]
    exact Nat.zero_le _

private def periodPeak (k : ℕ) : ℚ := (2 * (k + 1 : ℕ) : ℕ) / (19 * k + 2 : ℕ)

private theorem periodPeak_anti : Antitone periodPeak := by
  intro k l hkl
  unfold periodPeak
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  push_cast
  have h : (k : ℚ) ≤ l := by exact_mod_cast hkl
  nlinarith

private theorem periodRatio_le_peak (Q x : ℕ) (_hQ : 0 < Q) (hx : 0 < x) :
    (bandPrefix x (19 * Q) (2 * Q) : ℚ) / x ≤ periodPeak (x / (19 * Q)) := by
  let k := x / (19 * Q)
  let r := x % (19 * Q)
  have hsplit : x = 19 * Q * k + r := (Nat.div_add_mod x (19 * Q)).symm
  have hxq : (x : ℚ) = 19 * (Q : ℚ) * k + r := by exact_mod_cast hsplit
  unfold periodPeak
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  change ((k * (2 * Q) + min (2 * Q) r : ℕ) : ℚ) * _ ≤ _
  rcases le_total r (2 * Q) with hr | hr
  · rw [min_eq_right hr]
    push_cast
    rw [hxq]
    have h : (r : ℚ) ≤ 2 * Q := by exact_mod_cast hr
    nlinarith [mul_nonneg (show 0 ≤ (k : ℚ) by positivity) (show 0 ≤ 2 * (Q : ℚ) - r by linarith)]
  · rw [min_eq_left hr]
    push_cast
    rw [hxq]
    have h : 2 * (Q : ℚ) ≤ r := by exact_mod_cast hr
    nlinarith [mul_nonneg (show 0 ≤ (k : ℚ) + 1 by positivity) (show 0 ≤ (r : ℚ) - 2 * Q by linarith)]

private def tailRatio (Q x₀ : ℕ) : ℚ :=
  let k := x₀ / (19 * Q)
  if x₀ % (19 * Q) ≤ 2 * Q then periodPeak k
  else max ((bandPrefix x₀ (19 * Q) (2 * Q) : ℚ) / x₀) (periodPeak (k + 1))

private theorem periodRatio_le_tail (Q x₀ x : ℕ) (hQ : 0 < Q) (hx₀ : 0 < x₀) (hx : x₀ ≤ x) :
    (bandPrefix x (19 * Q) (2 * Q) : ℚ) / x ≤ tailRatio Q x₀ := by
  have hxpos : 0 < x := hx₀.trans_le hx
  have hquot := Nat.div_le_div_right (c := 19 * Q) hx
  unfold tailRatio
  dsimp only
  split_ifs with hr
  · exact (periodRatio_le_peak Q x hQ hxpos).trans (periodPeak_anti hquot)
  · by_cases he : x / (19 * Q) = x₀ / (19 * Q)
    · have ha := Nat.div_add_mod x (19 * Q)
      have hb := Nat.div_add_mod x₀ (19 * Q)
      rw [he] at ha
      have hmod : 2 * Q ≤ x % (19 * Q) := by omega
      have hsame : bandPrefix x (19 * Q) (2 * Q) = bandPrefix x₀ (19 * Q) (2 * Q) := by
        simp [bandPrefix, he, min_eq_left hmod, min_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hr))]
      rw [hsame]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hx)).trans
        (le_max_left _ _)
    · exact (periodRatio_le_peak Q x hQ hxpos).trans
        ((periodPeak_anti (show x₀ / (19 * Q) + 1 ≤ x / (19 * Q) by omega)).trans (le_max_right _ _))

private def oscillationMass (Q start : ℕ) (P : List Arc) : ℚ :=
  (P.map fun p => (p.2.2 * (p.2.1 - p.1) : ℕ) * tailRatio Q (19 * start * (p.2.1 - p.1))).sum

private theorem arcMass_le_tail (Q start w a b : ℕ) (hQ : 0 < Q) (hstart : 0 < start) (hw : start ≤ w) :
    (arcMass Q w a b : ℚ) ≤ (19 * w : ℕ) * ((b - a : ℕ) * tailRatio Q (19 * start * (b - a))) := by
  have hperiod := arcMass_le_period Q w a b hQ
  by_cases hlen : b - a = 0
  · have hzero : arcMass Q w a b = 0 := by simpa [hlen, bandPrefix] using hperiod
    simp [hlen, hzero]
  · have hx₀ : 0 < 19 * start * (b - a) := by positivity
    have hx : 19 * start * (b - a) ≤ 19 * w * (b - a) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 19 hw)
    have hp := periodRatio_le_tail Q _ _ hQ hx₀ hx
    have hden : (0 : ℚ) < (19 * w * (b - a) : ℕ) := by exact_mod_cast hx₀.trans_le hx
    have hp' := (div_le_iff₀ hden).mp hp
    have hcast : (arcMass Q w a b : ℚ) ≤ (bandPrefix (19 * w * (b - a)) (19 * Q) (2 * Q) : ℚ) := by
      exact_mod_cast hperiod
    refine hcast.trans (hp'.trans_eq ?_)
    push_cast
    ring

private theorem windowMass_le_tail (Q start w : ℕ) (P : List Arc)
    (hQ : 0 < Q) (hstart : 0 < start) (hw : start ≤ w) :
    (windowMass Q w P : ℚ) ≤ (19 * w : ℕ) * oscillationMass Q start P := by
  unfold windowMass oscillationMass
  rw [← List.foldl_map, ← List.sum_eq_foldl]
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
    have hp := mul_le_mul_of_nonneg_left (arcMass_le_tail Q start w p.1 p.2.1 hQ hstart hw)
      (show 0 ≤ (p.2.2 : ℚ) by positivity)
    simp only [Nat.cast_mul] at hp ih
    rw [mul_add]
    refine add_le_add (hp.trans_eq ?_) ih
    ring

private theorem highOscillationChecked {Q n d : ℕ} {P : List Arc} {T U W : ℕ}
    (hQ : 0 < Q) (hU : 1023 ≤ U)
    (hprefix : ∀ w ∈ List.range' 1024 (U - 1023), windowBound Q n d P T w)
    (htail : (d : ℚ) * oscillationMass Q (U + 1) P ≤ (n : ℚ) * T) :
    ∀ w ∈ List.range' 1024 (W - 1023), windowBound Q n d P T w := by
  intro w hw
  rw [List.mem_range'_1] at hw
  by_cases h : w ≤ U
  · exact hprefix w (List.mem_range'_1.mpr ⟨hw.1, by omega⟩)
  have hmass := windowMass_le_tail Q (U + 1) w P hQ (by omega) (by omega)
  unfold windowBound
  have hcast : (d : ℚ) * windowMass Q w P ≤ (n : ℚ) * ((19 * w * T : ℕ) : ℚ) := by
    calc
      _ ≤ (d : ℚ) * ((19 * w : ℕ) * oscillationMass Q (U + 1) P) :=
        mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg d)
      _ = (19 * w : ℕ) * ((d : ℚ) * oscillationMass Q (U + 1) P) := by ring
      _ ≤ (19 * w : ℕ) * ((n : ℚ) * T) :=
        mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg (19 * w))
      _ = _ := by push_cast; ring
  exact_mod_cast hcast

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

private def arcs401 : List Arc := [
  (30513, 31273, 1196),
  (33045, 33689, 1216),
  (141938, 142013, 4023),
  (142286, 142368, 4096),
  (201644, 201818, 1493),
  (247101, 247341, 993),
  (250133, 250480, 1167),
  (250767, 251080, 988),
  (327004, 327323, 883),
  (327798, 328149, 871),
  (331847, 332361, 592),
  (336843, 337250, 659),
  (337665, 338037, 1431),
  (395759, 395858, 2623),
  (396722, 396852, 1752),
  (400134, 400357, 1125),
  (401649, 401809, 1795),
  (402143, 402310, 632),
  (403641, 403764, 2451),
  (481968, 482190, 2158),
  (485635, 485942, 1541),
  (489232, 489766, 645),
  (490466, 491005, 734)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case401 : ∀ M, 401 ≤ M → M ≤ 408 → Case M := by
  exact groupChecked (lo := 401) (hi := 408) (Q := 1000000) (W := 5760)
    (an := 81) (ad := 400) (bn := 18999) (bd := 100000) (P := arcs401) (T := 8358935)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3545) (W := 5760) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs409 : List Arc := [
  (22464, 23571, 259),
  (29908, 30680, 568),
  (32389, 33050, 673),
  (141954, 142027, 4096),
  (167206, 167338, 1321),
  (196299, 196430, 1404),
  (201604, 201775, 1318),
  (202600, 202738, 1312),
  (248336, 248638, 808),
  (251982, 252255, 538),
  (252606, 252857, 1173),
  (323935, 324127, 1096),
  (327916, 328265, 878),
  (328697, 329077, 668),
  (334289, 334791, 279),
  (337600, 337969, 703),
  (396307, 396422, 859),
  (397745, 397905, 1539),
  (401608, 401787, 1313),
  (428702, 428785, 3630),
  (482311, 482542, 1213),
  (485907, 486221, 492),
  (489437, 489968, 525),
  (490647, 491184, 316)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case409 : ∀ M, 409 ≤ M → M ≤ 416 → Case M := by
  exact groupChecked (lo := 409) (hi := 416) (Q := 1000000) (W := 5663)
    (an := 3999) (ad := 20000) (bn := 3999) (bd := 20000) (P := arcs409) (T := 5853772)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3375) (W := 5663) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs417 : List Arc := [
  (26893, 27784, 556),
  (31759, 32435, 1137),
  (39058, 39412, 1126),
  (141634, 141700, 4096),
  (198258, 198419, 1553),
  (246025, 246249, 1280),
  (248367, 248665, 583),
  (250128, 250462, 1099),
  (252555, 252804, 993),
  (327226, 327542, 1833),
  (328795, 329170, 1022),
  (331126, 331591, 774),
  (338328, 338662, 1017),
  (396838, 396966, 805),
  (397320, 397463, 1974),
  (398250, 398423, 2454),
  (402537, 402687, 1618),
  (403509, 403632, 2533),
  (428699, 428781, 3870),
  (482641, 482881, 1429),
  (484972, 485309, 1087),
  (486169, 486489, 970),
  (489634, 490163, 1111)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case417 : ∀ M, 417 ≤ M → M ≤ 424 → Case M := by
  exact groupChecked (lo := 417) (hi := 424) (Q := 1000000) (W := 5869)
    (an := 1013) (ad := 5000) (bn := 18959) (bd := 100000) (P := arcs417) (T := 8208685)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3585) (W := 5869) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs425 : List Arc := [
  (26379, 27277, 600),
  (31152, 31843, 986),
  (33539, 34126, 221),
  (38312, 38692, 623),
  (195974, 196093, 2505),
  (198278, 198457, 1881),
  (201547, 201714, 2098),
  (202026, 202177, 2478),
  (203435, 203540, 2165),
  (246099, 246320, 1241),
  (250723, 251021, 339),
  (251310, 251595, 754),
  (252507, 252752, 1683),
  (285509, 285588, 3559),
  (286177, 286252, 4096),
  (327352, 327665, 774),
  (328103, 328446, 1173),
  (332690, 333208, 612),
  (337418, 337779, 887),
  (339028, 339328, 1016),
  (482958, 483208, 1567),
  (485247, 485588, 1109),
  (486422, 486747, 715),
  (488705, 489134, 536),
  (489823, 490350, 672)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case425 : ∀ M, 425 ≤ M → M ≤ 432 → Case M := by
  exact groupChecked (lo := 425) (hi := 432) (Q := 1000000) (W := 5308)
    (an := 9997) (ad := 50000) (bn := 9997) (bd := 50000) (P := arcs425) (T := 7937131)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3278) (W := 5308) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs433 : List Arc := [
  (25885, 26787, 629),
  (30569, 31272, 611),
  (32911, 33514, 365),
  (37594, 37998, 769),
  (142981, 143062, 4096),
  (143309, 143379, 3705),
  (196952, 197093, 2332),
  (201058, 201238, 2226),
  (202920, 203041, 1429),
  (246169, 246389, 1031),
  (250123, 250445, 1262),
  (251286, 251567, 922),
  (251871, 252133, 1037),
  (325961, 326217, 604),
  (326696, 326979, 666),
  (327473, 327745, 1037),
  (328209, 328548, 698),
  (335018, 335467, 763),
  (338119, 338447, 985),
  (396047, 396147, 2504),
  (401515, 401687, 1101),
  (403835, 403944, 1697),
  (483265, 483521, 1398),
  (485512, 485858, 1547),
  (488908, 489338, 845)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case433 : ∀ M, 433 ≤ M → M ≤ 440 → Case M := by
  exact groupChecked (lo := 433) (hi := 440) (Q := 1000000) (W := 5836)
    (an := 503) (ad := 2500) (bn := 19519) (bd := 100000) (P := arcs433) (T := 7593849)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3607) (W := 5836) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs441 : List Arc := [
  (30007, 30721, 249),
  (32305, 32923, 155),
  (36903, 37329, 241),
  (142977, 143055, 1024),
  (197895, 198057, 521),
  (198354, 198509, 588),
  (201494, 201657, 139),
  (201956, 202105, 477),
  (246237, 246455, 534),
  (249015, 249307, 193),
  (250121, 250437, 160),
  (286484, 286549, 998),
  (326828, 327110, 220),
  (327551, 327860, 310),
  (329035, 329399, 107),
  (337277, 337632, 275),
  (338053, 338379, 126),
  (338794, 339091, 137),
  (403309, 403430, 655),
  (404230, 404327, 240),
  (482495, 482637, 290),
  (483560, 483824, 288),
  (485768, 486117, 304),
  (489103, 489534, 151),
  (490183, 490704, 168)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case441 : ∀ M, 441 ≤ M → M ≤ 448 → Case M := by
  exact groupChecked (lo := 441) (hi := 448) (Q := 1000000) (W := 5987)
    (an := 201451) (ad := 1000000) (bn := 97093) (bd := 500000) (P := arcs441) (T := 1868204)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3611) (W := 5987) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs449 : List Arc := [
  (20435, 21531, 258),
  (29465, 30189, 609),
  (31722, 32353, 266),
  (33979, 34518, 336),
  (38494, 38847, 876),
  (196622, 196750, 2478),
  (201912, 202059, 1225),
  (246303, 246518, 994),
  (246868, 247072, 1615),
  (247941, 248188, 985),
  (248481, 248760, 1082),
  (285832, 285911, 4096),
  (286472, 286536, 3353),
  (327663, 327971, 1128),
  (328376, 328710, 984),
  (334205, 334668, 634),
  (337957, 338280, 579),
  (338720, 339016, 760),
  (397941, 398092, 2169),
  (398383, 398530, 1792),
  (403706, 403815, 2694),
  (481676, 481863, 1612),
  (483846, 484115, 836),
  (486015, 486367, 793),
  (490353, 490872, 566)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case449 : ∀ M, 449 ≤ M → M ≤ 456 → Case M := by
  exact groupChecked (lo := 449) (hi := 456) (Q := 1000000) (W := 6160)
    (an := 503) (ad := 2500) (bn := 19519) (bd := 100000) (P := arcs449) (T := 6871046)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3692) (W := 6160) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs457 : List Arc := [
  (31159, 31802, 287),
  (33377, 33930, 287),
  (37811, 38185, 327),
  (142355, 142428, 1024),
  (197115, 197222, 462),
  (246366, 246580, 293),
  (248507, 248782, 274),
  (249049, 249331, 356),
  (250672, 250951, 166),
  (251218, 251486, 106),
  (327036, 327317, 255),
  (328471, 328802, 207),
  (329173, 329529, 202),
  (337146, 337494, 231),
  (337865, 338185, 129),
  (338613, 338906, 450),
  (397109, 397234, 828),
  (397549, 397686, 306),
  (397985, 398113, 654),
  (398400, 398562, 501),
  (403200, 403320, 884),
  (428379, 428455, 904),
  (484121, 484396, 268),
  (485219, 485470, 172),
  (486253, 486609, 551),
  (489474, 489905, 249),
  (490518, 491034, 87)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case457 : ∀ M, 457 ≤ M → M ≤ 464 → Case M := by
  exact groupChecked (lo := 457) (hi := 464) (Q := 1000000) (W := 5756)
    (an := 20089) (ad := 100000) (bn := 19643) (bd := 100000) (P := arcs457) (T := 2318823)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3557) (W := 5756) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs465 : List Arc := [
  (26259, 27086, 140),
  (30616, 31270, 263),
  (32795, 33362, 253),
  (142061, 142127, 1024),
  (166781, 166907, 536),
  (198424, 198590, 497),
  (201850, 201994, 822),
  (203138, 203243, 645),
  (246427, 246639, 311),
  (249065, 249343, 370),
  (286135, 286204, 995),
  (286752, 286808, 514),
  (323640, 323798, 358),
  (328562, 328861, 306),
  (337071, 337415, 394),
  (338509, 338802, 467),
  (396736, 396848, 614),
  (398006, 398154, 593),
  (428382, 428457, 743),
  (485466, 485724, 345),
  (486484, 486842, 181),
  (488580, 489016, 306),
  (490677, 491189, 253)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case465 : ∀ M, 465 ≤ M → M ≤ 472 → Case M := by
  exact groupChecked (lo := 465) (hi := 472) (Q := 1000000) (W := 6451)
    (an := 20077) (ad := 100000) (bn := 19691) (bd := 100000) (P := arcs465) (T := 2150621)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3890) (W := 6451) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs473 : List Arc := [
  (25809, 26640, 492),
  (30092, 30755, 745),
  (32233, 32813, 796),
  (141777, 141837, 4096),
  (166430, 166554, 1081),
  (197205, 197340, 1816),
  (198047, 198182, 1337),
  (202671, 202789, 2000),
  (203104, 203210, 1730),
  (248557, 248824, 729),
  (251712, 251957, 969),
  (252250, 252479, 1057),
  (253304, 253499, 1036),
  (286129, 286197, 3143),
  (323820, 323981, 1445),
  (327944, 328245, 789),
  (328622, 328947, 623),
  (337000, 337340, 1043),
  (338443, 338734, 1160),
  (399695, 399888, 1406),
  (401822, 401953, 1822),
  (428684, 428757, 2156),
  (482583, 482793, 1030),
  (484645, 484930, 590),
  (485706, 485968, 1077),
  (490831, 491340, 881)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case473 : ∀ M, 473 ≤ M → M ≤ 480 → Case M := by
  exact groupChecked (lo := 473) (hi := 480) (Q := 1000000) (W := 6305)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs473) (T := 6826421)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3850) (W := 6305) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs481 : List Arc := [
  (29585, 30257, 437),
  (31690, 32282, 1145),
  (33796, 34306, 746),
  (38006, 38354, 831),
  (198067, 198219, 1171),
  (201792, 201933, 1739),
  (202616, 202732, 1652),
  (246544, 246751, 775),
  (247071, 247269, 710),
  (248075, 248310, 784),
  (248580, 248843, 1217),
  (250111, 250401, 909),
  (285532, 285603, 4096),
  (326679, 326933, 763),
  (327343, 327620, 896),
  (328708, 329030, 621),
  (329376, 329721, 1427),
  (338346, 338635, 719),
  (339059, 339323, 1133),
  (397256, 397379, 2554),
  (399702, 399889, 611),
  (401784, 401933, 1824),
  (403033, 403151, 2765),
  (428682, 428754, 3700),
  (482866, 483082, 1452),
  (484894, 485183, 1216),
  (485937, 486204, 1513),
  (489986, 490415, 1334)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case481 : ∀ M, 481 ≤ M → M ≤ 488 → Case M := by
  exact groupChecked (lo := 481) (hi := 488) (Q := 1000000) (W := 5911)
    (an := 20041) (ad := 100000) (bn := 3967) (bd := 20000) (P := arcs481) (T := 8191049)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3629) (W := 5911) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs489 : List Arc := [
  (18743, 19815, 200),
  (27025, 27783, 591),
  (31165, 31767, 782),
  (37377, 37743, 913),
  (141236, 141285, 4096),
  (142967, 143039, 3084),
  (143257, 143321, 3218),
  (196893, 197017, 1742),
  (198106, 198238, 2060),
  (246599, 246805, 810),
  (248603, 248862, 1265),
  (250109, 250395, 935),
  (253195, 253387, 1439),
  (326106, 326337, 992),
  (327451, 327726, 1252),
  (336886, 337220, 987),
  (337584, 337894, 737),
  (338253, 338540, 1171),
  (396900, 397011, 2077),
  (398106, 398249, 2047),
  (399705, 399891, 1655),
  (403401, 403508, 1348),
  (483139, 483362, 2311),
  (485135, 485428, 1054),
  (490145, 490574, 1001)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case489 : ∀ M, 489 ≤ M → M ≤ 496 → Case M := by
  exact groupChecked (lo := 489) (hi := 496) (Q := 1000000) (W := 6502)
    (an := 1003) (ad := 5000) (bn := 19759) (bd := 100000) (P := arcs489) (T := 7318720)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4047) (W := 6502) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs497 : List Arc := [
  (26584, 27347, 1055),
  (30658, 31269, 729),
  (32694, 33230, 597),
  (36768, 37151, 741),
  (142964, 143034, 3988),
  (195757, 195853, 3429),
  (198143, 198274, 1473),
  (246653, 246857, 2291),
  (248625, 248881, 1076),
  (249123, 249386, 957),
  (250107, 250389, 663),
  (253143, 253334, 960),
  (326876, 327128, 1084),
  (327555, 327795, 1634),
  (328198, 328493, 905),
  (334793, 335190, 663),
  (338193, 338479, 1505),
  (338850, 339112, 872),
  (397338, 397459, 1744),
  (397742, 397873, 1534),
  (398143, 398267, 2464),
  (399710, 399893, 1545),
  (402941, 403058, 2748),
  (428112, 428176, 4096),
  (483404, 483632, 2598),
  (485369, 485665, 1938),
  (486378, 486654, 587),
  (490300, 490727, 1146)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case497 : ∀ M, 497 ≤ M → M ≤ 504 → Case M := by
  exact groupChecked (lo := 497) (hi := 504) (Q := 1000000) (W := 5961)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs497) (T := 9275986)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3703) (W := 5961) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs505 : List Arc := [
  (26158, 26925, 514),
  (30166, 30786, 891),
  (32170, 32716, 1007),
  (34174, 34647, 863),
  (142403, 142470, 4096),
  (142681, 142752, 3313),
  (196601, 196714, 2124),
  (199715, 199894, 2215),
  (202106, 202232, 3193),
  (244763, 244915, 1417),
  (246705, 246907, 2299),
  (248165, 248391, 1561),
  (250106, 250383, 1604),
  (326988, 327240, 1100),
  (327622, 327894, 1868),
  (328922, 329236, 883),
  (333439, 333875, 684),
  (336779, 337107, 274),
  (338106, 338389, 1603),
  (396990, 397100, 3181),
  (398161, 398301, 1430),
  (403684, 403781, 3252),
  (483661, 483894, 2027),
  (485596, 485894, 1952),
  (486589, 486868, 1350),
  (490450, 490876, 922)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case505 : ∀ M, 505 ≤ M → M ≤ 512 → Case M := by
  exact groupChecked (lo := 505) (hi := 512) (Q := 1000000) (W := 5888)
    (an := 10001) (ad := 50000) (bn := 19991) (bd := 100000) (P := arcs505) (T := 9523291)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3649) (W := 5888) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs513 : List Arc := [
  (29690, 30318, 466),
  (31662, 32219, 729),
  (33635, 34120, 568),
  (37580, 37922, 1204),
  (142409, 142475, 4096),
  (166770, 166885, 747),
  (195504, 195591, 3274),
  (200892, 201048, 1171),
  (201669, 201804, 1845),
  (202064, 202189, 2405),
  (246755, 246955, 749),
  (250104, 250377, 715),
  (251084, 251328, 702),
  (253045, 253233, 674),
  (286653, 286706, 2479),
  (323910, 324061, 569),
  (328345, 328636, 1695),
  (332162, 332573, 677),
  (337382, 337685, 1249),
  (338687, 338947, 575),
  (397048, 397157, 749),
  (397807, 397936, 2220),
  (428399, 428468, 3744),
  (483910, 484148, 1175),
  (485815, 486116, 1207),
  (489625, 490053, 870),
  (490595, 491020, 871)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case513 : ∀ M, 513 ≤ M → M ≤ 520 → Case M := by
  exact groupChecked (lo := 513) (hi := 520) (Q := 1000000) (W := 6631)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs513) (T := 6930993)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4045) (W := 6631) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs521 : List Arc := [
  (31171, 31736, 1411),
  (33112, 33609, 1248),
  (35054, 35481, 510),
  (196326, 196430, 2330),
  (198213, 198357, 2067),
  (201653, 201787, 2192),
  (246804, 247002, 1413),
  (248687, 248933, 1146),
  (249163, 249414, 1018),
  (250102, 250371, 777),
  (285544, 285612, 2468),
  (286640, 286693, 3229),
  (326553, 326784, 1274),
  (327167, 327417, 1092),
  (328429, 328718, 592),
  (330926, 331293, 1083),
  (337967, 338246, 993),
  (338594, 338852, 863),
  (400103, 400277, 1057),
  (401647, 401787, 812),
  (402799, 402914, 2531),
  (403577, 403674, 2198),
  (428402, 428469, 4096),
  (480399, 480518, 1581),
  (485118, 485334, 1009),
  (486028, 486332, 2041),
  (488863, 489218, 644),
  (490736, 491159, 899)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case521 : ∀ M, 521 ≤ M → M ≤ 528 → Case M := by
  exact groupChecked (lo := 521) (hi := 528) (Q := 1000000) (W := 6394)
    (an := 9997) (ad := 50000) (bn := 9997) (bd := 50000) (P := arcs521) (T := 8181408)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3937) (W := 6394) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs529 : List Arc := [
  (30694, 31268, 1343),
  (32606, 33113, 1047),
  (36430, 36803, 1115),
  (166767, 166878, 1951),
  (197124, 197243, 1339),
  (201621, 201754, 2927),
  (246851, 247048, 1294),
  (248707, 248949, 1310),
  (250101, 250366, 1041),
  (285283, 285344, 2322),
  (286085, 286147, 2987),
  (286628, 286680, 2148),
  (323573, 323709, 1801),
  (327270, 327518, 1700),
  (328511, 328771, 1172),
  (334070, 334468, 836),
  (338533, 338791, 1470),
  (396394, 396484, 3508),
  (397130, 397238, 1663),
  (397868, 397994, 2214),
  (402006, 402116, 1904),
  (402377, 402499, 1377),
  (428672, 428738, 4096),
  (480689, 480815, 2061),
  (486235, 486540, 1928),
  (489027, 489383, 1336),
  (490873, 491295, 934)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case529 : ∀ M, 529 ≤ M → M ≤ 536 → Case M := by
  exact groupChecked (lo := 529) (hi := 536) (Q := 1000000) (W := 6983)
    (an := 19993) (ad := 100000) (bn := 19993) (bd := 100000) (P := arcs529) (T := 8591926)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4146) (W := 6983) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs537 : List Arc := [
  (26465, 27177, 657),
  (30231, 30813, 606),
  (32115, 32631, 863),
  (196068, 196163, 2229),
  (197177, 197269, 1600),
  (197899, 198032, 1345),
  (201968, 202089, 1499),
  (251035, 251270, 1224),
  (251506, 251728, 624),
  (251979, 252188, 1222),
  (253383, 253553, 1331),
  (285551, 285615, 1743),
  (286080, 286141, 4096),
  (327369, 327584, 565),
  (327965, 328231, 664),
  (328564, 328848, 533),
  (332213, 332607, 484),
  (334058, 334449, 428),
  (337810, 338086, 846),
  (339083, 339320, 949),
  (399732, 399901, 1327),
  (402721, 402834, 1468),
  (403837, 403925, 1778),
  (482792, 482983, 1567),
  (484614, 484863, 756),
  (485551, 485776, 1121),
  (486435, 486743, 545),
  (490078, 490502, 845)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case537 : ∀ M, 537 ≤ M → M ≤ 544 → Case M := by
  exact groupChecked (lo := 537) (hi := 544) (Q := 1000000) (W := 6387)
    (an := 9997) (ad := 50000) (bn := 9997) (bd := 50000) (P := arcs537) (T := 6332688)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3934) (W := 6387) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs545 : List Arc := [
  (26072, 26787, 851),
  (29783, 30371, 731),
  (31638, 32163, 805),
  (142955, 143020, 4096),
  (143216, 143274, 1382),
  (196846, 196956, 2891),
  (200098, 200266, 1481),
  (201577, 201706, 1626),
  (201950, 202071, 1349),
  (246942, 247135, 1288),
  (249199, 249440, 964),
  (251020, 251252, 1234),
  (251484, 251703, 559),
  (252865, 253047, 834),
  (253333, 253502, 1386),
  (285553, 285616, 885),
  (326845, 327074, 1314),
  (327433, 327680, 1594),
  (328641, 328923, 897),
  (337135, 337427, 449),
  (337760, 338034, 660),
  (338987, 339223, 854),
  (397207, 397314, 1497),
  (401571, 401706, 1468),
  (403412, 403508, 1696),
  (483039, 483235, 2378),
  (484835, 485087, 922),
  (485758, 485987, 1590),
  (489342, 489698, 521)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case545 : ∀ M, 545 ≤ M → M ≤ 552 → Case M := by
  exact groupChecked (lo := 545) (hi := 552) (Q := 1000000) (W := 6422)
    (an := 3999) (ad := 20000) (bn := 3999) (bd := 20000) (P := arcs545) (T := 7308772)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3886) (W := 6422) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs553 : List Arc := [
  (27519, 28175, 128),
  (31175, 31709, 244),
  (33003, 33475, 211),
  (38488, 38776, 274),
  (142697, 142761, 579),
  (142953, 143016, 811),
  (198324, 198446, 828),
  (201548, 201676, 314),
  (202651, 202753, 781),
  (246986, 247177, 304),
  (250097, 250350, 144),
  (251005, 251234, 447),
  (253284, 253452, 401),
  (326335, 326546, 418),
  (327527, 327772, 367),
  (337073, 337362, 120),
  (337688, 337959, 196),
  (338305, 338559, 499),
  (397963, 398086, 624),
  (401556, 401676, 299),
  (403733, 403820, 631),
  (428158, 428216, 1024),
  (481510, 481655, 243),
  (483279, 483480, 268),
  (485049, 485305, 379),
  (485959, 486192, 275),
  (490359, 490779, 305)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case553 : ∀ M, 553 ≤ M → M ≤ 560 → Case M := by
  exact groupChecked (lo := 553) (hi := 560) (Q := 1000000) (W := 6950)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs553) (T := 1963892)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4296) (W := 6950) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs561 : List Arc := [
  (27122, 27782, 469),
  (30726, 31267, 812),
  (32528, 33009, 450),
  (36131, 36493, 417),
  (37933, 38235, 796),
  (142448, 142508, 1004),
  (196584, 196685, 1783),
  (198338, 198474, 1158),
  (201534, 201662, 1292),
  (202604, 202705, 2653),
  (247028, 247217, 1333),
  (248779, 249009, 941),
  (250095, 250345, 799),
  (250991, 251217, 1098),
  (285809, 285872, 4096),
  (286320, 286374, 3076),
  (326445, 326655, 1250),
  (328764, 329042, 974),
  (337032, 337320, 694),
  (337617, 337887, 472),
  (338225, 338477, 1278),
  (338834, 339068, 743),
  (396946, 397043, 2098),
  (398338, 398469, 2030),
  (402599, 402709, 928),
  (483513, 483718, 1598),
  (485258, 485516, 1448),
  (486155, 486391, 801),
  (490494, 490912, 1053)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case561 : ∀ M, 561 ≤ M → M ≤ 568 → Case M := by
  exact groupChecked (lo := 561) (hi := 568) (Q := 1000000) (W := 6797)
    (an := 3999) (ad := 20000) (bn := 3999) (bd := 20000) (P := arcs561) (T := 6786567)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4252) (W := 6797) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs569 : List Arc := [
  (26737, 27400, 801),
  (30289, 30837, 730),
  (32066, 32555, 584),
  (142206, 142262, 2819),
  (166182, 166278, 1341),
  (197323, 197438, 2157),
  (198367, 198488, 1460),
  (201507, 201633, 1551),
  (201864, 201981, 1420),
  (245342, 245490, 919),
  (247069, 247256, 1152),
  (249232, 249464, 611),
  (250094, 250340, 755),
  (285808, 285870, 4096),
  (324229, 324374, 888),
  (327677, 327920, 504),
  (328270, 328503, 1030),
  (329402, 329693, 965),
  (334019, 334392, 615),
  (338147, 338397, 858),
  (396285, 396367, 2797),
  (398367, 398496, 1555),
  (482019, 482176, 638),
  (483740, 483949, 956),
  (485461, 485722, 1452),
  (489782, 490137, 778),
  (490625, 491041, 628)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case569 : ∀ M, 569 ≤ M → M ≤ 576 → Case M := by
  exact groupChecked (lo := 569) (hi := 576) (Q := 1000000) (W := 6877)
    (an := 4999) (ad := 25000) (bn := 4999) (bd := 25000) (P := arcs569) (T := 6084691)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4133) (W := 6877) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs577 : List Arc := [
  (26362, 27029, 499),
  (29865, 30419, 477),
  (33368, 33809, 625),
  (35119, 35504, 817),
  (141971, 142023, 4096),
  (196336, 196430, 1862),
  (198043, 198169, 1246),
  (198395, 198514, 2265),
  (245405, 245552, 1697),
  (247109, 247295, 1437),
  (249242, 249471, 1146),
  (250963, 251183, 795),
  (252705, 252881, 329),
  (327764, 328005, 1284),
  (328321, 328579, 815),
  (334009, 334375, 575),
  (335171, 335504, 645),
  (338096, 338345, 975),
  (401489, 401605, 1526),
  (402531, 402640, 1459),
  (403570, 403658, 2539),
  (428418, 428479, 3650),
  (483961, 484173, 1753),
  (485659, 485921, 953),
  (486530, 486772, 663),
  (489920, 490275, 495)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case577 : ∀ M, 577 ≤ M → M ≤ 584 → Case M := by
  exact groupChecked (lo := 577) (hi := 584) (Q := 1000000) (W := 7161)
    (an := 9997) (ad := 50000) (bn := 9997) (bd := 50000) (P := arcs577) (T := 5941137)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4415) (W := 7161) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs585 : List Arc := [
  (25998, 26667, 650),
  (31179, 31684, 1014),
  (32907, 33356, 1018),
  (141981, 142033, 3880),
  (197059, 197165, 1872),
  (198408, 198527, 972),
  (201815, 201931, 1615),
  (245467, 245614, 1178),
  (247148, 247332, 1155),
  (248411, 248613, 677),
  (248828, 249050, 532),
  (250091, 250331, 840),
  (250950, 251168, 922),
  (252668, 252843, 732),
  (326722, 326931, 1009),
  (327270, 327495, 1394),
  (328397, 328652, 1028),
  (328948, 329219, 665),
  (329520, 329788, 749),
  (338606, 338837, 1025),
  (400782, 400918, 1550),
  (401815, 401921, 2199),
  (403178, 403272, 3260),
  (403871, 403951, 1908),
  (428663, 428722, 4096),
  (482501, 482667, 902),
  (483366, 483501, 700),
  (485038, 485228, 1005),
  (485851, 486116, 1998),
  (490055, 490409, 659)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case585 : ∀ M, 585 ≤ M → M ≤ 592 → Case M := by
  exact groupChecked (lo := 585) (hi := 592) (Q := 1000000) (W := 7207)
    (an := 19993) (ad := 100000) (bn := 19993) (bd := 100000) (P := arcs585) (T := 7025411)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4447) (W := 7207) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs593 : List Arc := [
  (22237, 23015, 246),
  (30755, 31266, 374),
  (32458, 32916, 1039),
  (34162, 34566, 699),
  (37569, 37866, 708),
  (143191, 143245, 3807),
  (196101, 196188, 1768),
  (197762, 197880, 1046),
  (201785, 201899, 1413),
  (247186, 247368, 1421),
  (248844, 249063, 1474),
  (250090, 250327, 1187),
  (252632, 252805, 1307),
  (326247, 326441, 1092),
  (327360, 327584, 1180),
  (327902, 328141, 1299),
  (333991, 334349, 733),
  (338525, 338755, 726),
  (339102, 339316, 631),
  (397098, 397194, 2469),
  (397439, 397542, 2673),
  (398098, 398215, 1124),
  (402797, 402897, 1067),
  (403480, 403567, 1869),
  (428661, 428720, 4096),
  (484385, 484604, 1388),
  (485236, 485429, 901),
  (486038, 486305, 1572),
  (490186, 490540, 742)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case593 : ∀ M, 593 ≤ M → M ≤ 600 → Case M := by
  exact groupChecked (lo := 593) (hi := 600) (Q := 1000000) (W := 7365)
    (an := 801) (ad := 4000) (bn := 19899) (bd := 100000) (P := arcs593) (T := 6749930)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4584) (W := 7365) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs601 : List Arc := [
  (18576, 19458, 170),
  (30341, 30858, 1109),
  (32022, 32487, 1344),
  (35383, 35744, 857),
  (142946, 143005, 4096),
  (143183, 143236, 4092),
  (196808, 196907, 2196),
  (198123, 198230, 2275),
  (247222, 247403, 1286),
  (248859, 249075, 741),
  (250089, 250323, 1281),
  (251767, 251959, 1551),
  (253020, 253181, 2259),
  (326884, 327092, 1225),
  (327448, 327642, 1477),
  (327982, 328220, 824),
  (328518, 328770, 884),
  (333981, 334335, 421),
  (337337, 337597, 596),
  (337904, 338149, 1608),
  (397145, 397241, 1790),
  (398447, 398571, 1550),
  (400756, 400895, 1387),
  (401770, 401874, 2129),
  (403099, 403192, 2900),
  (404095, 404169, 2015),
  (482957, 483133, 2191),
  (485428, 485625, 1823),
  (486220, 486488, 1712),
  (490314, 490667, 861)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case601 : ∀ M, 601 ≤ M → M ≤ 608 → Case M := by
  exact groupChecked (lo := 601) (hi := 608) (Q := 1000000) (W := 7207)
    (an := 3999) (ad := 20000) (bn := 3999) (bd := 20000) (P := arcs601) (T := 8293793)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4425) (W := 7207) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs609 : List Arc := [
  (26622, 27246, 525),
  (29939, 30462, 515),
  (31597, 32069, 772),
  (34914, 35285, 767),
  (142944, 143002, 3327),
  (197497, 197606, 1480),
  (201740, 201853, 2003),
  (202074, 202180, 1698),
  (202723, 202813, 1485),
  (247258, 247437, 1033),
  (249281, 249499, 1102),
  (250912, 251122, 960),
  (252980, 253140, 1982),
  (326977, 327185, 1138),
  (327505, 327727, 750),
  (328059, 328270, 769),
  (328588, 328838, 643),
  (333972, 334320, 867),
  (337836, 338079, 896),
  (396860, 396947, 890),
  (399762, 399913, 1094),
  (403712, 403792, 2825),
  (428195, 428249, 4096),
  (481567, 481700, 1277),
  (483177, 483356, 1616),
  (485616, 485816, 1176),
  (486398, 486667, 918),
  (490439, 490791, 768)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case609 : ∀ M, 609 ≤ M → M ≤ 616 → Case M := by
  exact groupChecked (lo := 609) (hi := 616) (Q := 1000000) (W := 7369)
    (an := 3999) (ad := 20000) (bn := 3999) (bd := 20000) (P := arcs609) (T := 6231060)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4499) (W := 7369) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs617 : List Arc := [
  (26273, 26900, 153),
  (31183, 31662, 210),
  (32820, 33249, 114),
  (34457, 34837, 319),
  (196570, 196662, 310),
  (198168, 198288, 633),
  (249290, 249506, 399),
  (251310, 251508, 288),
  (252941, 253100, 528),
  (253354, 253504, 363),
  (285800, 285858, 1024),
  (327068, 327246, 272),
  (327588, 327809, 195),
  (328110, 328345, 341),
  (332358, 332703, 156),
  (337770, 338011, 287),
  (338876, 339088, 339),
  (397848, 397956, 571),
  (398173, 398288, 309),
  (399766, 399914, 339),
  (403338, 403424, 707),
  (403995, 404069, 729),
  (428200, 428253, 623),
  (483391, 483574, 279),
  (484981, 485208, 233),
  (485798, 486002, 446),
  (486571, 486842, 296),
  (490560, 490912, 241)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case617 : ∀ M, 617 ≤ M → M ≤ 624 → Case M := by
  exact groupChecked (lo := 617) (hi := 624) (Q := 1000000) (W := 7171)
    (an := 4999) (ad := 25000) (bn := 4999) (bd := 25000) (P := arcs617) (T := 1833752)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4371) (W := 7171) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs625 : List Arc := [
  (25934, 26563, 744),
  (30780, 31265, 1213),
  (32396, 32832, 372),
  (34011, 34400, 465),
  (166752, 166846, 965),
  (197244, 197347, 774),
  (202657, 202747, 1981),
  (247327, 247503, 1426),
  (250889, 251094, 1749),
  (251293, 251489, 1396),
  (252903, 253061, 662),
  (253311, 253460, 1419),
  (285799, 285856, 2939),
  (323983, 324108, 726),
  (326614, 326807, 1062),
  (327127, 327334, 1035),
  (328184, 328417, 1071),
  (331323, 331638, 347),
  (337727, 337967, 769),
  (338795, 339006, 1639),
  (396934, 397021, 2672),
  (397882, 397989, 2707),
  (399137, 399271, 2130),
  (402974, 403066, 1180),
  (403622, 403702, 2813),
  (428430, 428486, 4096),
  (482030, 482173, 1477),
  (485169, 485398, 982),
  (485976, 486183, 2314),
  (490679, 491029, 571)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case625 : ∀ M, 625 ≤ M → M ≤ 632 → Case M := by
  exact groupChecked (lo := 625) (hi := 632) (Q := 1000000) (W := 7672)
    (an := 19993) (ad := 100000) (bn := 19993) (bd := 100000) (P := arcs625) (T := 6999411)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4668) (W := 7672) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs633 : List Arc := [
  (27198, 27782, 195),
  (30387, 30878, 596),
  (33577, 33974, 844),
  (38362, 38618, 1045),
  (142048, 142096, 2195),
  (196344, 196430, 1594),
  (248529, 248719, 963),
  (248916, 249122, 751),
  (250084, 250306, 886),
  (252866, 253023, 908),
  (327722, 327941, 609),
  (328764, 329010, 852),
  (329275, 329534, 174),
  (330828, 331126, 363),
  (337127, 337379, 498),
  (338202, 338427, 1004),
  (338717, 338927, 769),
  (397279, 397372, 1570),
  (398216, 398329, 1894),
  (400720, 400847, 1088),
  (401671, 401787, 657),
  (402620, 402717, 1440),
  (403259, 403344, 1856),
  (428431, 428487, 4096),
  (483803, 483992, 1347),
  (485353, 485584, 1137),
  (486150, 486359, 763),
  (490005, 490362, 219),
  (490794, 491144, 726)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case633 : ∀ M, 633 ≤ M → M ≤ 640 → Case M := by
  exact groupChecked (lo := 633) (hi := 640) (Q := 1000000) (W := 7555)
    (an := 3999) (ad := 20000) (bn := 3999) (bd := 20000) (P := arcs633) (T := 5047777)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4734) (W := 7555) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs641 : List Arc := [
  (30005, 30500, 775),
  (31579, 32029, 241),
  (33154, 33558, 846),
  (34729, 35087, 809),
  (142057, 142105, 2641),
  (197005, 197100, 1437),
  (198238, 198342, 1408),
  (201961, 202063, 745),
  (248929, 249133, 606),
  (249698, 249917, 520),
  (250867, 251067, 695),
  (251261, 251453, 569),
  (252830, 252986, 769),
  (253228, 253375, 1342),
  (327799, 328017, 1515),
  (331370, 331678, 603),
  (337603, 337840, 953),
  (338134, 338357, 979),
  (338666, 338876, 659),
  (397320, 397413, 1312),
  (397931, 398036, 1412),
  (400083, 400226, 1315),
  (402904, 402995, 1323),
  (403839, 403913, 2511),
  (428655, 428709, 4096),
  (484001, 484193, 1567),
  (485533, 485766, 708),
  (486320, 486531, 1598),
  (490907, 491255, 921)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case641 : ∀ M, 641 ≤ M → M ≤ 648 → Case M := by
  exact groupChecked (lo := 641) (hi := 648) (Q := 1000000) (W := 7627)
    (an := 2499) (ad := 12500) (bn := 2499) (bd := 12500) (P := arcs641) (T := 5619964)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4792) (W := 7627) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs649 : List Arc := [
  (26521, 27110, 672),
  (31187, 31642, 826),
  (32742, 33153, 967),
  (143162, 143212, 2454),
  (196129, 196209, 1972),
  (197649, 197754, 1419),
  (199476, 199608, 1503),
  (200393, 200527, 529),
  (245907, 246048, 1055),
  (248565, 248751, 1114),
  (249702, 249918, 844),
  (252795, 252950, 676),
  (253188, 253334, 1327),
  (286017, 286069, 4096),
  (327353, 327558, 1122),
  (328371, 328600, 1002),
  (331898, 332216, 679),
  (337563, 337799, 748),
  (338067, 338289, 749),
  (338592, 338800, 728),
  (397050, 397136, 965),
  (398257, 398368, 959),
  (401937, 402044, 913),
  (402559, 402655, 2172),
  (403482, 403562, 1225),
  (482682, 482837, 2001),
  (485708, 485943, 1427),
  (486485, 486698, 899),
  (489506, 489809, 640),
  (490247, 490601, 393)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case649 : ∀ M, 649 ≤ M → M ≤ 656 → Case M := by
  exact groupChecked (lo := 649) (hi := 656) (Q := 1000000) (W := 7573)
    (an := 9999) (ad := 50000) (bn := 9999) (bd := 50000) (P := arcs649) (T := 5850880)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4645) (W := 7573) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs657 : List Arc := [
  (26195, 26787, 979),
  (30803, 31264, 785),
  (32339, 32757, 765),
  (142938, 142993, 4096),
  (196776, 196866, 1790),
  (198278, 198392, 534),
  (245956, 246096, 732),
  (249333, 249536, 854),
  (250846, 251042, 1027),
  (251230, 251418, 1092),
  (252761, 252915, 1771),
  (253149, 253294, 818),
  (285580, 285633, 1583),
  (326945, 327108, 1138),
  (327433, 327637, 1490),
  (327924, 328140, 768),
  (333925, 334249, 429),
  (338023, 338244, 1473),
  (339038, 339233, 726),
  (396786, 396866, 1812),
  (397977, 398081, 2097),
  (399780, 399919, 1439),
  (401608, 401720, 1632),
  (403134, 403219, 1816),
  (403751, 403824, 1904),
  (482889, 483048, 1654),
  (484384, 484581, 539),
  (485154, 485326, 817),
  (485879, 486115, 1889),
  (489631, 489934, 619)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case657 : ∀ M, 657 ≤ M → M ≤ 664 → Case M := by
  exact groupChecked (lo := 657) (hi := 664) (Q := 1000000) (W := 7607)
    (an := 3999) (ad := 20000) (bn := 3999) (bd := 20000) (P := arcs657) (T := 6309852)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4614) (W := 7607) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs665 : List Arc := [
  (30429, 30895, 202),
  (31947, 32370, 191),
  (34982, 35320, 168),
  (38017, 38270, 177),
  (142937, 142990, 1024),
  (195924, 195999, 441),
  (200683, 200808, 223),
  (201595, 201702, 602),
  (246004, 246144, 191),
  (248967, 249165, 147),
  (249341, 249542, 251),
  (252728, 252880, 327),
  (253111, 253255, 203),
  (327001, 327192, 282),
  (328481, 328708, 195),
  (332427, 332749, 158),
  (334929, 335225, 62),
  (336954, 337200, 90),
  (337959, 338179, 266),
  (338472, 338679, 138),
  (396221, 396289, 533),
  (399783, 399920, 183),
  (401893, 401999, 573),
  (402795, 402884, 327),
  (428227, 428276, 772),
  (483092, 483253, 333),
  (484569, 484768, 160),
  (485329, 485504, 194),
  (486046, 486283, 278),
  (489754, 490056, 164),
  (490477, 490829, 119)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case665 : ∀ M, 665 ≤ M → M ≤ 672 → Case M := by
  exact groupChecked (lo := 665) (hi := 672) (Q := 1000000) (W := 7969)
    (an := 20001) (ad := 100000) (bn := 3999) (bd := 20000) (P := arcs665) (T := 1383629)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4886) (W := 7969) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs673 : List Arc := [
  (30064, 30535, 717),
  (31564, 31993, 555),
  (33063, 33450, 522),
  (34562, 34908, 830),
  (37561, 37824, 785),
  (142515, 142566, 4096),
  (142725, 142778, 3804),
  (198025, 198133, 2199),
  (199786, 199921, 1138),
  (201572, 201677, 2641),
  (202175, 202268, 1795),
  (202762, 202842, 1386),
  (246051, 246190, 1563),
  (250079, 250288, 1078),
  (252695, 252847, 1515),
  (253073, 253217, 1330),
  (327563, 327765, 1604),
  (328544, 328770, 553),
  (336906, 337149, 629),
  (337411, 337642, 1101),
  (337897, 338115, 427),
  (338403, 338609, 881),
  (338910, 339104, 726),
  (397738, 397835, 922),
  (401572, 401682, 1106),
  (403064, 403148, 1363),
  (481829, 481957, 1288),
  (484749, 484951, 848),
  (485500, 485678, 868),
  (486209, 486448, 1564),
  (489873, 490175, 631),
  (490588, 490939, 618)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case673 : ∀ M, 673 ≤ M → M ≤ 680 → Case M := by
  exact groupChecked (lo := 673) (hi := 680) (Q := 1000000) (W := 7935)
    (an := 9997) (ad := 50000) (bn := 9997) (bd := 50000) (P := arcs673) (T := 6361666)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4798) (W := 7935) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs681 : List Arc := [
  (26745, 27301, 621),
  (31190, 31624, 657),
  (32671, 33065, 823),
  (34153, 34506, 892),
  (37116, 37388, 686),
  (142312, 142360, 3856),
  (142519, 142569, 4096),
  (197178, 197271, 2689),
  (198340, 198440, 2048),
  (246097, 246235, 883),
  (248631, 248810, 1092),
  (248991, 249184, 651),
  (250078, 250285, 1176),
  (252663, 252814, 1608),
  (253037, 253179, 989),
  (327638, 327839, 1431),
  (328111, 328324, 1424),
  (335381, 335659, 738),
  (337356, 337586, 787),
  (337856, 338074, 1039),
  (338335, 338540, 1231),
  (398051, 398152, 2050),
  (398345, 398440, 1473),
  (401560, 401658, 2916),
  (402733, 402822, 1832),
  (403613, 403686, 2810),
  (483482, 483649, 890),
  (484925, 485129, 1209),
  (485667, 485847, 2066),
  (486368, 486608, 1261),
  (489990, 490292, 404),
  (490697, 491046, 757)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case681 : ∀ M, 681 ≤ M → M ≤ 688 → Case M := by
  exact groupChecked (lo := 681) (hi := 688) (Q := 1000000) (W := 7942)
    (an := 4999) (ad := 25000) (bn := 4999) (bd := 25000) (P := arcs681) (T := 7283444)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4900) (W := 7942) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs689 : List Arc := [
  (26432, 26990, 175),
  (30824, 31264, 193),
  (32288, 32688, 158),
  (33753, 34113, 161),
  (196351, 196429, 667),
  (197219, 197291, 567),
  (201537, 201641, 256),
  (201832, 201930, 515),
  (246142, 246278, 297),
  (250444, 250637, 229),
  (250806, 250994, 249),
  (251172, 251353, 240),
  (253001, 253143, 309),
  (285999, 286047, 701),
  (327219, 327408, 229),
  (327711, 327887, 244),
  (328647, 328870, 179),
  (333899, 334210, 231),
  (337797, 338013, 270),
  (338763, 338956, 246),
  (396924, 397003, 379),
  (398357, 398463, 442),
  (399789, 399923, 279),
  (403867, 403936, 286),
  (428443, 428494, 1024),
  (483670, 483841, 223),
  (485097, 485303, 252),
  (485830, 486013, 303),
  (486524, 486765, 303),
  (490104, 490406, 282)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case689 : ∀ M, 689 ≤ M → M ≤ 696 → Case M := by
  exact groupChecked (lo := 689) (hi := 696) (Q := 1000000) (W := 7995)
    (an := 20001) (ad := 100000) (bn := 3999) (bd := 20000) (P := arcs689) (T := 1519640)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4944) (W := 7995) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs697 : List Arc := [
  (26126, 26686, 915),
  (30467, 30911, 977),
  (31915, 32320, 335),
  (33362, 33728, 1203),
  (142121, 142165, 2051),
  (196959, 197046, 1618),
  (198375, 198485, 1320),
  (199509, 199634, 1945),
  (246185, 246321, 1618),
  (249014, 249203, 1196),
  (249370, 249563, 1286),
  (252602, 252750, 1815),
  (252967, 253108, 2456),
  (327296, 327485, 1420),
  (327758, 327958, 650),
  (336782, 337020, 894),
  (337739, 337954, 1576),
  (338716, 338908, 1491),
  (339672, 339841, 1691),
  (396676, 396749, 1672),
  (398092, 398192, 1849),
  (398380, 398485, 2268),
  (401515, 401622, 1710),
  (402954, 403037, 1688),
  (403535, 403608, 1713),
  (428444, 428495, 1868),
  (428648, 428698, 4096),
  (483855, 484027, 1787),
  (485265, 485473, 1269),
  (485990, 486175, 2337),
  (486676, 486918, 796),
  (489496, 489808, 489)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case697 : ∀ M, 697 ≤ M → M ≤ 704 → Case M := by
  exact groupChecked (lo := 697) (hi := 704) (Q := 1000000) (W := 8068)
    (an := 9997) (ad := 50000) (bn := 9997) (bd := 50000) (P := arcs697) (T := 7614893)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4879) (W := 8068) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs705 : List Arc := [
  (27257, 27781, 184),
  (30119, 30567, 260),
  (31549, 31960, 42),
  (32980, 33352, 165),
  (34411, 34745, 217),
  (196153, 196226, 543),
  (198398, 198496, 316),
  (201504, 201606, 436),
  (246228, 246363, 129),
  (249025, 249212, 271),
  (250076, 250276, 247),
  (251145, 251323, 144),
  (252572, 252719, 330),
  (252933, 253073, 535),
  (285589, 285639, 979),
  (285993, 286041, 1024),
  (327828, 328027, 163),
  (328286, 328496, 330),
  (334840, 335122, 251),
  (337701, 337915, 238),
  (338164, 338366, 335),
  (338647, 338838, 381),
  (396433, 396501, 577),
  (397833, 397927, 225),
  (399515, 399640, 299),
  (401504, 401600, 405),
  (401785, 401887, 445),
  (402636, 402723, 764),
  (482640, 482781, 397),
  (484035, 484210, 480),
  (485430, 485639, 318),
  (486146, 486333, 322),
  (489614, 489924, 141),
  (490324, 490625, 178)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case705 : ∀ M, 705 ≤ M → M ≤ 712 → Case M := by
  exact groupChecked (lo := 705) (hi := 712) (Q := 1000000) (W := 8149)
    (an := 20001) (ad := 100000) (bn := 3999) (bd := 20000) (P := arcs705) (T := 1820063)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4939) (W := 8149) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs713 : List Arc := [
  (29778, 30398, 189),
  (32607, 33168, 302),
  (34021, 34553, 143),
  (39679, 40093, 298),
  (53823, 53943, 1024),
  (200357, 200483, 622),
  (201483, 201595, 656),
  (202606, 202704, 825),
  (246249, 246404, 868),
  (250779, 250967, 470),
  (251487, 251665, 522),
  (252900, 253056, 444),
  (255004, 255128, 563),
  (326943, 327147, 522),
  (327397, 327609, 512),
  (334821, 335107, 275),
  (337645, 337877, 303),
  (338580, 338815, 520),
  (397010, 397108, 820),
  (397848, 397956, 875),
  (482736, 482976, 476),
  (484123, 484388, 397),
  (485510, 485801, 457),
  (486223, 486488, 459)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case713 : ∀ M, 713 ≤ M → M ≤ 716 → Case M := by
  exact groupChecked (lo := 713) (hi := 716) (Q := 1000000) (W := 6335)
    (an := 9999) (ad := 50000) (bn := 9999) (bd := 50000) (P := arcs713) (T := 2431621)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3586) (W := 6335) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs717 : List Arc := [
  (29610, 30230, 937),
  (31017, 31607, 777),
  (32423, 32985, 713),
  (33830, 34362, 448),
  (35236, 35740, 516),
  (53520, 53646, 4096),
  (198134, 198238, 2801),
  (244887, 245024, 3039),
  (246629, 246770, 771),
  (250074, 250272, 843),
  (251479, 251656, 2390),
  (252529, 252689, 2699),
  (252883, 253039, 2120),
  (327421, 327633, 2299),
  (327897, 328116, 2006),
  (331565, 331852, 1665),
  (338083, 338325, 2209),
  (397030, 397129, 1381),
  (398414, 398527, 2535),
  (399522, 399645, 4020),
  (402871, 402974, 2448),
  (481452, 481667, 2038),
  (482832, 483072, 2323),
  (485590, 485881, 1536),
  (486299, 486564, 1825)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case717 : ∀ M, 717 ≤ M → M ≤ 720 → Case M := by
  exact groupChecked (lo := 717) (hi := 720) (Q := 1000000) (W := 6374)
    (an := 251) (ad := 1250) (bn := 19679) (bd := 100000) (P := arcs717) (T := 9658638)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3577) (W := 6374) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs721 : List Arc := [
  (32242, 32804, 1200),
  (35039, 35544, 1213),
  (37836, 38284, 1273),
  (53221, 53352, 3636),
  (54620, 54722, 4096),
  (201743, 201850, 3787),
  (244915, 245052, 2245),
  (246648, 246788, 1486),
  (248699, 248877, 1902),
  (250074, 250271, 830),
  (252867, 253022, 3256),
  (328369, 328597, 2441),
  (331579, 331865, 1087),
  (337591, 337839, 1628),
  (338063, 338284, 1167),
  (338986, 339213, 1449),
  (398145, 398255, 1273),
  (399522, 399648, 2917),
  (400353, 400476, 3175),
  (482926, 483166, 1762),
  (484298, 484563, 1293),
  (485669, 485960, 717),
  (486374, 486639, 2070),
  (490484, 490835, 955)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case721 : ∀ M, 721 ≤ M → M ≤ 724 → Case M := by
  exact groupChecked (lo := 721) (hi := 724) (Q := 1000000) (W := 6192)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs721) (T := 9292965)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3479) (W := 6192) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs725 : List Arc := [
  (30672, 31263, 235),
  (32063, 32625, 271),
  (37626, 38075, 397),
  (52925, 53061, 1024),
  (54316, 54424, 631),
  (246311, 246464, 626),
  (247003, 247149, 289),
  (250074, 250269, 412),
  (251462, 251637, 560),
  (254921, 255044, 875),
  (327048, 327250, 297),
  (327494, 327704, 308),
  (328410, 328637, 426),
  (332497, 332798, 268),
  (335261, 335535, 265),
  (338492, 338725, 407),
  (397333, 397434, 585),
  (398157, 398267, 591),
  (398703, 398819, 474),
  (399525, 399650, 637),
  (400350, 400473, 408),
  (481655, 481871, 240),
  (483019, 483260, 552),
  (484383, 484649, 170),
  (485748, 486038, 461),
  (486448, 486714, 398)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case725 : ∀ M, 725 ≤ M → M ≤ 728 → Case M := by
  exact groupChecked (lo := 725) (hi := 728) (Q := 1000000) (W := 6173)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs725) (T := 2348812)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3466) (W := 6173) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs729 : List Arc := [
  (26353, 26883, 248),
  (30502, 30926, 204),
  (31885, 32274, 283),
  (34651, 34969, 310),
  (142735, 142784, 1024),
  (196549, 196626, 259),
  (197904, 198001, 619),
  (199532, 199652, 320),
  (201731, 201825, 862),
  (203649, 203707, 550),
  (244997, 245106, 136),
  (246350, 246483, 635),
  (249734, 249927, 439),
  (250762, 250941, 421),
  (252836, 252973, 612),
  (285787, 285836, 701),
  (327099, 327275, 386),
  (327565, 327728, 377),
  (328007, 328203, 268),
  (328450, 328656, 151),
  (329356, 329582, 157),
  (332504, 332800, 212),
  (338004, 338204, 113),
  (338471, 338660, 284),
  (338939, 339118, 219),
  (397091, 397168, 348),
  (399532, 399650, 605),
  (401724, 401823, 158),
  (403099, 403176, 656),
  (403654, 403722, 454),
  (483202, 483352, 739),
  (485901, 486115, 694),
  (486594, 486787, 433),
  (489950, 490258, 105),
  (490637, 490936, 171)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case729 : ∀ M, 729 ≤ M → M ≤ 736 → Case M := by
  exact groupChecked (lo := 729) (hi := 736) (Q := 1000000) (W := 8145)
    (an := 19999) (ad := 100000) (bn := 19999) (bd := 100000) (P := arcs729) (T := 2133999)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4870) (W := 8145) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs737 : List Arc := [
  (30168, 30760, 222),
  (31536, 32101, 146),
  (34272, 34781, 197),
  (37008, 37462, 250),
  (39744, 40143, 183),
  (53424, 53548, 920),
  (54792, 54889, 1024),
  (245024, 245159, 583),
  (249401, 249587, 508),
  (250753, 250936, 464),
  (251095, 251273, 463),
  (252805, 252957, 846),
  (327149, 327349, 461),
  (328028, 328245, 250),
  (328489, 328714, 329),
  (331170, 331442, 405),
  (337966, 338184, 466),
  (338408, 338638, 296),
  (397110, 397207, 224),
  (398993, 399110, 1002),
  (399802, 399928, 900),
  (402793, 402894, 669),
  (481950, 482168, 536),
  (483293, 483534, 472),
  (484635, 484900, 272),
  (485326, 485564, 440),
  (486666, 486932, 350)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case737 : ∀ M, 737 ≤ M → M ≤ 740 → Case M := by
  exact groupChecked (lo := 737) (hi := 740) (Q := 1000000) (W := 6318)
    (an := 19997) (ad := 100000) (bn := 19997) (bd := 100000) (P := arcs737) (T := 2503957)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3507) (W := 6318) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs741 : List Arc := [
  (30004, 30596, 175),
  (34086, 34596, 218),
  (36807, 37263, 244),
  (38167, 38596, 221),
  (53133, 53263, 1024),
  (54494, 54596, 424),
  (200342, 200464, 485),
  (201696, 201801, 674),
  (245051, 245186, 644),
  (246390, 246541, 397),
  (246737, 246875, 151),
  (249404, 249589, 445),
  (250749, 250931, 268),
  (252789, 252941, 512),
  (327611, 327819, 640),
  (328509, 328732, 384),
  (331179, 331450, 483),
  (338387, 338596, 340),
  (398194, 398302, 794),
  (399803, 399928, 591),
  (482047, 482265, 272),
  (483382, 483624, 285),
  (484717, 484982, 189),
  (485404, 485642, 414),
  (486052, 486341, 345),
  (489404, 489724, 138)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case741 : ∀ M, 741 ≤ M → M ≤ 744 → Case M := by
  exact groupChecked (lo := 741) (hi := 744) (Q := 1000000) (W := 6276)
    (an := 1) (ad := 5) (bn := 19999) (bd := 100000) (P := arcs741) (T := 2104891)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 3473) (W := 6276) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

private def arcs745 : List Arc := [
  (29842, 30353, 476),
  (31195, 31676, 444),
  (32548, 32999, 694),
  (33901, 34321, 1061),
  (36608, 36967, 835),
  (142547, 142594, 2761),
  (198209, 198309, 2280),
  (201956, 202057, 2097),
  (203301, 203387, 4096),
  (246755, 246892, 1344),
  (247082, 247226, 2177),
  (248410, 248577, 1707),
  (249077, 249255, 1806),
  (250410, 250593, 183),
  (253441, 253582, 1000),
  (254788, 254910, 1637),
  (327223, 327398, 2428),
  (328112, 328307, 1209),
  (330309, 330563, 930),
  (337909, 338126, 1977),
  (338803, 339003, 945),
  (399541, 399659, 2181),
  (403036, 403113, 2976),
  (403580, 403648, 3474),
  (482189, 482361, 2376),
  (484838, 485064, 1364),
  (485520, 485720, 1696),
  (486163, 486415, 1466)
]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private theorem case745 : ∀ M, 745 ≤ M → M ≤ 750 → Case M := by
  exact groupChecked (lo := 745) (hi := 750) (Q := 1000000) (W := 7721)
    (an := 9997) (ad := 50000) (bn := 9997) (bd := 50000) (P := arcs745) (T := 7578549)
    (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)
    (blocksChecked (by decide +kernel))
    (highOscillationChecked (U := 4580) (W := 7721) (by decide) (by decide)
      (blocksChecked (by decide +kernel)) (by decide +kernel))
    (by decide)

end RunnerProof

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro M hmin hmax
  change RunnerProof.Case M
  by_cases h584 : M ≤ 584
  ·
    by_cases h488 : M ≤ 488
    ·
      by_cases h440 : M ≤ 440
      ·
        by_cases h416 : M ≤ 416
        ·
          by_cases h408 : M ≤ 408
          ·
            exact RunnerProof.case401 M (by omega) (by omega)
          ·
            exact RunnerProof.case409 M (by omega) (by omega)
        ·
          by_cases h424 : M ≤ 424
          ·
            exact RunnerProof.case417 M (by omega) (by omega)
          ·
            by_cases h432 : M ≤ 432
            ·
              exact RunnerProof.case425 M (by omega) (by omega)
            ·
              exact RunnerProof.case433 M (by omega) (by omega)
      ·
        by_cases h464 : M ≤ 464
        ·
          by_cases h448 : M ≤ 448
          ·
            exact RunnerProof.case441 M (by omega) (by omega)
          ·
            by_cases h456 : M ≤ 456
            ·
              exact RunnerProof.case449 M (by omega) (by omega)
            ·
              exact RunnerProof.case457 M (by omega) (by omega)
        ·
          by_cases h472 : M ≤ 472
          ·
            exact RunnerProof.case465 M (by omega) (by omega)
          ·
            by_cases h480 : M ≤ 480
            ·
              exact RunnerProof.case473 M (by omega) (by omega)
            ·
              exact RunnerProof.case481 M (by omega) (by omega)
    ·
      by_cases h536 : M ≤ 536
      ·
        by_cases h512 : M ≤ 512
        ·
          by_cases h496 : M ≤ 496
          ·
            exact RunnerProof.case489 M (by omega) (by omega)
          ·
            by_cases h504 : M ≤ 504
            ·
              exact RunnerProof.case497 M (by omega) (by omega)
            ·
              exact RunnerProof.case505 M (by omega) (by omega)
        ·
          by_cases h520 : M ≤ 520
          ·
            exact RunnerProof.case513 M (by omega) (by omega)
          ·
            by_cases h528 : M ≤ 528
            ·
              exact RunnerProof.case521 M (by omega) (by omega)
            ·
              exact RunnerProof.case529 M (by omega) (by omega)
      ·
        by_cases h560 : M ≤ 560
        ·
          by_cases h544 : M ≤ 544
          ·
            exact RunnerProof.case537 M (by omega) (by omega)
          ·
            by_cases h552 : M ≤ 552
            ·
              exact RunnerProof.case545 M (by omega) (by omega)
            ·
              exact RunnerProof.case553 M (by omega) (by omega)
        ·
          by_cases h568 : M ≤ 568
          ·
            exact RunnerProof.case561 M (by omega) (by omega)
          ·
            by_cases h576 : M ≤ 576
            ·
              exact RunnerProof.case569 M (by omega) (by omega)
            ·
              exact RunnerProof.case577 M (by omega) (by omega)
  ·
    by_cases h680 : M ≤ 680
    ·
      by_cases h632 : M ≤ 632
      ·
        by_cases h608 : M ≤ 608
        ·
          by_cases h592 : M ≤ 592
          ·
            exact RunnerProof.case585 M (by omega) (by omega)
          ·
            by_cases h600 : M ≤ 600
            ·
              exact RunnerProof.case593 M (by omega) (by omega)
            ·
              exact RunnerProof.case601 M (by omega) (by omega)
        ·
          by_cases h616 : M ≤ 616
          ·
            exact RunnerProof.case609 M (by omega) (by omega)
          ·
            by_cases h624 : M ≤ 624
            ·
              exact RunnerProof.case617 M (by omega) (by omega)
            ·
              exact RunnerProof.case625 M (by omega) (by omega)
      ·
        by_cases h656 : M ≤ 656
        ·
          by_cases h640 : M ≤ 640
          ·
            exact RunnerProof.case633 M (by omega) (by omega)
          ·
            by_cases h648 : M ≤ 648
            ·
              exact RunnerProof.case641 M (by omega) (by omega)
            ·
              exact RunnerProof.case649 M (by omega) (by omega)
        ·
          by_cases h664 : M ≤ 664
          ·
            exact RunnerProof.case657 M (by omega) (by omega)
          ·
            by_cases h672 : M ≤ 672
            ·
              exact RunnerProof.case665 M (by omega) (by omega)
            ·
              exact RunnerProof.case673 M (by omega) (by omega)
    ·
      by_cases h720 : M ≤ 720
      ·
        by_cases h704 : M ≤ 704
        ·
          by_cases h688 : M ≤ 688
          ·
            exact RunnerProof.case681 M (by omega) (by omega)
          ·
            by_cases h696 : M ≤ 696
            ·
              exact RunnerProof.case689 M (by omega) (by omega)
            ·
              exact RunnerProof.case697 M (by omega) (by omega)
        ·
          by_cases h712 : M ≤ 712
          ·
            exact RunnerProof.case705 M (by omega) (by omega)
          ·
            by_cases h716 : M ≤ 716
            ·
              exact RunnerProof.case713 M (by omega) (by omega)
            ·
              exact RunnerProof.case717 M (by omega) (by omega)
      ·
        by_cases h736 : M ≤ 736
        ·
          by_cases h724 : M ≤ 724
          ·
            exact RunnerProof.case721 M (by omega) (by omega)
          ·
            by_cases h728 : M ≤ 728
            ·
              exact RunnerProof.case725 M (by omega) (by omega)
            ·
              exact RunnerProof.case729 M (by omega) (by omega)
        ·
          by_cases h740 : M ≤ 740
          ·
            exact RunnerProof.case737 M (by omega) (by omega)
          ·
            by_cases h744 : M ≤ 744
            ·
              exact RunnerProof.case741 M (by omega) (by omega)
            ·
              exact RunnerProof.case745 M (by omega) (by omega)
