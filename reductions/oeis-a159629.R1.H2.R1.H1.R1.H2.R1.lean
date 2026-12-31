import OMAReductions.R_oeis_a159629_R1_H2_R1_H1_R1
-- Credit: @kumagi
/-!
# A159629: compress the first 47 deletions and localize the tail

Source: https://oeis.org/A159629 (V. Shevelev), statement by @max-otc.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a159629.R1.H2.R1.H1.R1.lean
Credit: @billylubanski for the parent reduction, arithmetic, follow, clearance
and positive checkpoint algorithm (also PR #261575). Below we certify a
negative scan as well. It gives an exact common endpoint at input 79².

This proves the deletion test outright through index j = 35. For all
indices through 47 only a single comparison is needed. On the remaining
tail, work backwards from the least terminal value to obtain a local
criterion. Both conditions are necessary. Both are still open.
-/

namespace OMA.R_oeis_a159629_R1_H2_R1_H1_R1_H2_R1
open OMA.S_oeis_a159629
open OMA.R_oeis_a159629_R1_H2_R1 (base_step)
open OMA.R_oeis_a159629_R1_H2_R1_H1_R1 (finite_matches)

/-- One fixed match from the doubled boundary at 47 to the base walk. -/
def H1 : Prop :=
  ∃ m ≥ 79, ∃ f : ℕ → ℕ, 8836 ≤ f 2209 ∧ f (m^2) ≤ seq 4 (m^2-1) ∧
    ∀ i, 2209 ≤ i → i < m^2 → f i < f (i+1) ∧ c (f (i+1)) = c (i+1)

/-- The remaining test uses only individual blocks. The first cut has rank
2j-1. A surviving cut must be tight at every step, i.e. moving its left
endpoint one square higher destroys the match. -/
def H2 : Prop :=
  ∀ j : ℕ, 48 ≤ j → seq 4 (j^2-1) ≤ (2*j-1)^2 →
    (∃ g : ℕ → ℕ, (2*j-1)^2 ≤ g (j^2) ∧ g ((j+1)^2) ≤ (2*j)^2 ∧
      ∀ i, j^2 ≤ i → i < (j+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) →
    ∃ m > j+1, ∀ y : ℕ → ℕ, y j = 2*j-1 →
      (∀ k, j ≤ k → k ≤ m → k+j-1 ≤ y k ∧ y k < 2*k) →
      (∀ k, j ≤ k → k < m → y k < y (k+1) ∧
        ∃ g : ℕ → ℕ, (y k)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (y (k+1))^2 ∧
          ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) →
      ∃ k, j ≤ k ∧ k < m ∧ ∃ g : ℕ → ℕ,
        (y k+1)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (y (k+1))^2 ∧
          ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)

section Arithmetic

-- Scaling proof by @Geespe, adapted from @anywheredoor.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a159629.R1.lean#L26-L96 (via LTS Wiki)
private theorem represents_four (n : ℕ) : (∃ f : Fin 4 → ℕ, ∑ i, (f i)^2 = n) := by
  obtain ⟨a, b, d, e, h⟩ := Nat.sum_four_squares n
  refine ⟨![a, b, d, e], ?_⟩
  simpa [Fin.sum_univ_succ, Nat.add_assoc] using h

private theorem represents_c (n : ℕ) : (∃ f : Fin (c n) → ℕ, ∑ i, (f i)^2 = n) := by
  have hs : {k : ℕ | ∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n}.Nonempty :=
    ⟨4, represents_four n⟩
  exact Nat.sInf_mem hs

private theorem c_le {n k : ℕ} (h : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n)) : c n ≤ k :=
  Nat.sInf_le h

private theorem c_le_four (n : ℕ) : c n ≤ 4 := c_le (represents_four n)

private theorem sq_mod_four (a : ℕ) : a ^ 2 % 4 = a % 2 := by
  rw [show a = 2 * (a / 2) + a % 2 by omega]
  generalize a / 2 = b
  have hg : (2 * b + a % 2) ^ 2 = 4 * (b ^ 2 + b * (a % 2)) + (a % 2)^2 := by ring
  rw [hg]
  have hm : a % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h : a % 2 <;> omega

private theorem sum_sq_mod_four (k : ℕ) (f : Fin k → ℕ) :
    (∑ i, (f i) ^ 2) % 4 = (∑ i, f i % 2) % 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Nat.add_mod, Nat.add_mod (f 0 % 2)]
    rw [sq_mod_four, ih]
    have : f 0 % 2 < 4 := by omega
    rw [Nat.mod_eq_of_lt this]

private theorem represents_scale_up {n k : ℕ} (h : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n)) : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = (4*n)) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i => 2 * f i, ?_⟩
  simp only [mul_pow]
  norm_num
  rw [← Finset.mul_sum, hf]

private theorem represents_scale_down {n k : ℕ} (hk : k < 4) (h : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = (4*n))) :
    (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n) := by
  obtain ⟨f, hf⟩ := h
  have hle : (∑ i, f i % 2) ≤ k := by
    calc
      (∑ i, f i % 2) ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun _ _ => by omega
      _ = k := by simp
  have hz : (∑ i, f i % 2) % 4 = 0 := by
    rw [← sum_sq_mod_four, hf]
    omega
  have hzero : (∑ i, f i % 2) = 0 := by omega
  have heven (i : Fin k) : f i % 2 = 0 := by
    have hterm := Finset.single_le_sum (f := fun i => f i % 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  refine ⟨fun i => f i / 2, ?_⟩
  have hsum : (∑ i, (f i) ^ 2) = 4 * ∑ i, (f i / 2) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hdiv : f i = 2 * (f i / 2) := by have := heven i; omega
    nth_rw 1 [hdiv]
    ring
  rw [hsum] at hf
  change (∑ i, (f i / 2) ^ 2) = n
  omega

private theorem c_four_mul (n : ℕ) : c (4*n) = c n := by
  refine le_antisymm (c_le (represents_scale_up (represents_c n))) ?_

  by_cases h : c (4*n) < 4
  · exact c_le (represents_scale_down h (represents_c (4*n)))
  · exact (c_le_four n).trans (by omega)

private theorem arithmetic : OMA.R_oeis_a159629_R1_H2_R1.H2 := by
  refine ⟨c_four_mul, ?_⟩
  intro x hx
  constructor
  · intro hc
    have rep := represents_c x
    rw [hc] at rep
    obtain ⟨f, hf⟩ := rep
    exact ⟨f 0, by simpa using hf.symm⟩
  · rintro ⟨r, hr⟩
    have hle : c x ≤ 1 := c_le ⟨fun _ => r, by simpa using hr.symm⟩
    have hne : c x ≠ 0 := by
      intro hz
      have rep := represents_c x
      rw [hz] at rep
      obtain ⟨f, hf⟩ := rep
      simp at hf
      omega
    omega


end Arithmetic
private theorem follow (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (v : ℕ → ℕ)
    (hs : seq 4 (a-1) ≤ v a)
    (hv : ∀ i, a ≤ i → i < b → v i < v (i+1) ∧ c (v (i+1)) = c (i+1)) :
    seq 4 (b-1) ≤ v b := by
  induction b, hab using Nat.le_induction with
  | base => exact hs
  | succ b hb ih =>
    have h := (ih (fun i hi hi' => hv i hi (by omega))).trans_lt (hv b hb (by omega)).1
    have hh : c (v (b+1)) = c (b-1+2) := by
      rw [show b-1+2 = b+1 by omega]
      exact (hv b hb (by omega)).2
    rw [show b+1-1 = b-1+1 by omega, seq]
    exact Nat.sInf_le (show v (b+1) ∈ {x : ℕ | seq 4 (b-1) < x ∧ c x = c (b-1+2)} from ⟨h,hh⟩)

private theorem clearance (x k r : ℕ) (hk : 1 ≤ k)
    (hc : c x = c (k^2)) (hx : r^2 < x) : (r+1)^2 ≤ x := by
  have ht := (arithmetic.2 (k^2) (by positivity)).mpr ⟨k,rfl⟩
  obtain ⟨s, hs⟩ := (arithmetic.2 x (by omega)).mp (hc.trans ht)
  rw [hs] at hx ⊢
  exact Nat.pow_le_pow_left (show r+1 ≤ s from by nlinarith) 2



/-- Soundness of concatenating checkpoints for a one-pass match. -/
private theorem assemble (table : ℕ → ℕ) (scan : ℕ → ℕ → ℕ → ℕ) (cut alt : ℕ → ℕ)
    (ble : ∀ x y : ℕ, x ≤ 23716 → y ≤ 23716 →
      (∀ k : Fin 4, (table k).testBit x = (table k).testBit y) → c x ≤ c y)
    (zero : ∀ b w, scan b w 0 = b)
    (step : ∀ b w n, scan b w (n+1) =
      if ∀ k : Fin 4, (table k).testBit (scan b w n+1) = (table k).testBit (w+n+1)
      then scan b w n+1 else scan b w n)
    (agree : ∀ x y : ℕ, x ≤ 23716 → y ≤ 23716 → c x = c y →
      ∀ k : Fin 4, (table k).testBit x = (table k).testBit y)
    (checked : ∀ r : Fin 246, scan (cut r) (4 + 96*r.val) 96 = cut (r.val+1))
    (checked' : ∀ r : Fin 155, scan (alt r) (8836 + 96*r.val) 96 = alt (r.val+1))
    (short : scan 2209 8649 187 = 2304)
    (last : scan (cut 246) 23620 95 = 6240)
    (h0 : cut 0 = 1) (hm : cut 87 = 2238)
    (h1 : alt 0 = 2304) (ht : alt 155 = 6241) :
    23716 ≤ seq 4 6240 ∧ seq 4 2208 ≤ 8649 ∧
    (∃ g : ℕ → ℕ, 8649 ≤ g 2209 ∧ g 2304 ≤ 8836 ∧
      ∀ i, 2209 ≤ i → i < 2304 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) ∧
    (∃ g : ℕ → ℕ, 8836 ≤ g 2304 ∧ g 6241 ≤ 23716 ∧
      ∀ i, 2304 ≤ i → i < 6241 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) := by
  let state := fun (a z b w : ℕ) => a ≤ b ∧ b ≤ w ∧
    ∃ g : ℕ → ℕ, z ≤ g a ∧ g b ≤ w ∧
      ∀ i, a ≤ i → i < b → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)
  have init (a z : ℕ) (haz : a ≤ z) : state a z a z :=
    ⟨le_rfl, haz, fun _ => z, le_rfl, le_rfl, fun _ hi hi' => False.elim (by omega)⟩
  have advance (a z b w : ℕ) (h : state a z b w) (n : ℕ) :
      w+n ≤ 23716 → state a z (scan b w n) (w+n) := by
    induction n with
    | zero => rw [zero]; exact fun _ => h
    | succ n ih =>
      intro hn
      let s := scan b w n
      obtain ⟨ha, hw, f, hf, hf', fs⟩ := ih (by omega)
      rw [step]
      change state a z
        (if ∀ k : Fin 4, (table k).testBit (s+1) = (table k).testBit (w+n+1)
          then s+1 else s) (w+n+1)
      change a ≤ s at ha
      change s ≤ w+n at hw
      change f s ≤ w+n at hf'
      split
      next same =>
        refine ⟨by omega, by omega, fun t => if t ≤ s then f t else w+n+1,
          by simpa only [if_pos ha] using hf, by simp, ?_⟩
        intro i hi hi'
        dsimp only
        by_cases hlt : i < s
        · rw [if_pos hlt.le, if_pos (show i+1 ≤ s by omega)]
          exact fs i hi hlt
        have he : i = s := by omega
        subst i
        rw [if_pos le_rfl, if_neg (show ¬ s+1 ≤ s by omega)]
        exact ⟨by omega, le_antisymm
          (ble _ _ hn (by omega) (fun k => (same k).symm))
          (ble _ _ (by omega) hn same)⟩
      next => exact ⟨ha, by omega, f, hf, by omega, fs⟩
  have walk (a z l : ℕ) (d : ℕ → ℕ) (haz : a ≤ z) (hb : z+96*l ≤ 23716)
      (ini : d 0 = a) (ck : ∀ r : Fin l, scan (d r) (z + 96*r.val) 96 = d (r.val+1))
      (n : ℕ) (hn : n ≤ l) : state a z (d n) (z+96*n) := by
    induction n with
    | zero => rw [ini]; exact init _ _ haz
    | succ n ih =>
      have h := advance _ _ _ _ (ih (by omega)) 96 (by omega)
      have hs : scan (d n) (z+96*n) 96 = d (n+1) := ck ⟨n, by omega⟩
      rw [hs] at h
      rwa [show z+96*(n+1) = z+96*n+96 by omega]
  -- If the next greedy value is still beyond the scanned output,
  -- this remains true after any number of candidate outputs.
  have beyond (b w n : ℕ) (hb : 1 ≤ b) (hw : b ≤ w) (hs : w < seq 4 b)
      (hn : w+n ≤ 23716) :
      1 ≤ scan b w n ∧ scan b w n ≤ w+n ∧ w+n < seq 4 (scan b w n) := by
    induction n with
    | zero => rw [zero]; exact ⟨hb,hw,hs⟩
    | succ n ih =>
      obtain ⟨hp,hle,hl⟩ := ih (by omega)
      rw [step]
      split
      · have h := (base_step arithmetic (scan b w n+1) (by omega)).1
        rw [Nat.add_sub_cancel] at h
        omega
      next h =>
        refine ⟨hp,by omega,?_⟩
        by_contra! bad
        have he : seq 4 (scan b w n) = w+n+1 := by omega
        have col := (base_step arithmetic _ hp).2.1
        rw [he] at col
        exact h (agree _ _ (by omega) (by omega) col.symm)
  have far (i) (hi : i ≤ 246) :
      1 ≤ cut i ∧ cut i ≤ 4+96*i ∧ 4+96*i < seq 4 (cut i) := by
    induction i with
    | zero =>
      rw [h0]
      exact ⟨le_rfl,by decide,(base_step arithmetic 1 le_rfl).1⟩
    | succ i ih =>
      obtain ⟨hp,hw,hs⟩ := ih (by omega)
      have h := beyond _ _ 96 hp hw hs (by omega)
      have eq : scan (cut i) (4+96*i) 96 = cut (i+1) := checked ⟨i,by omega⟩
      rw [eq] at h
      rwa [show 4+96*(i+1) = 4+96*i+96 by omega]
  obtain ⟨hp,hw,hs⟩ := far 246 le_rfl
  have lb := (beyond _ 23620 95 hp hw hs (by decide)).2.2
  rw [last] at lb
  have pref := walk 1 4 246 cut (by decide) (by decide) h0 checked 87 (by decide)
  rw [hm] at pref
  obtain ⟨p,hp,hend,ps⟩ := pref.2.2
  have small := follow 1 2238 le_rfl (by decide) p hp ps
  have mono (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) : seq 4 (a-1) ≤ seq 4 (b-1) := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hb ih =>
      rw [Nat.add_sub_cancel]
      exact ih.trans (base_step arithmetic b (by omega)).1.le
  have left := advance 2209 8649 2209 8649 (init _ _ (by decide)) 187 (by decide)
  rw [short] at left
  have right := walk 2304 8836 155 alt (by decide) (by decide) h1 checked' 155 le_rfl
  rw [ht] at right
  exact ⟨lb,(mono 2209 2238 (by decide) (by decide)).trans
    (small.trans (hend.trans (by decide))),left.2.2,right.2.2⟩

/- Both directions of the bit test are used. In particular a missed
color certifies that the next base value has not yet been passed. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem checkpoints :
    23716 ≤ seq 4 6240 ∧ seq 4 2208 ≤ 8649 ∧
    (∃ g : ℕ → ℕ, 8649 ≤ g 2209 ∧ g 2304 ≤ 8836 ∧
      ∀ i, 2209 ≤ i → i < 2304 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) ∧
    (∃ g : ℕ → ℕ, 8836 ≤ g 2304 ∧ g 6241 ≤ 23716 ∧
      ∀ i, 2304 ≤ i → i < 6241 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) := by
  let addSq := fun (bits : ℕ) (m : ℕ) =>
    Nat.rec (motive := fun _ => ℕ) bits (fun a prev => prev ||| (bits <<< (a+1)^2)) m
  have spec (bits m n : ℕ) : (addSq bits m).testBit n = true ↔
      ∃ a ≤ m, a^2 ≤ n ∧ bits.testBit (n-a^2) = true := by
    induction m with
    | zero => simp [addSq]
    | succ m ih =>
      change (addSq bits m ||| (bits <<< (m+1)^2)).testBit n = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨a, ha, h⟩ | h)
        · exact ⟨a, ha.trans (Nat.le_succ _), h⟩
        · exact ⟨m+1, le_rfl, h⟩
      · rintro ⟨a, ha, h⟩
        rcases lt_or_eq_of_le ha with hl|rfl
        · exact Or.inl ⟨a, by omega, h⟩
        · exact Or.inr h
  let table := fun k : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun _ t => addSq t 154) k
  have th (k n : ℕ) (hn : n ≤ 23716) :
      (table k).testBit n = true ↔ ∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n := by
    induction k generalizing n with
    | zero =>
      change (1 : ℕ).testBit n = true ↔ _
      rw [show 1 = (2 : ℕ)^0 by decide, Nat.testBit_two_pow]
      simp
    | succ k ih =>
      change (addSq (table k) 154).testBit n = true ↔ _
      rw [spec]
      constructor
      · rintro ⟨a, _, hle, hbit⟩
        obtain ⟨f, hf⟩ := (ih (n-a^2) (by omega)).mp hbit
        refine ⟨Fin.cons a f, ?_⟩
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hf]
        omega
      · rintro ⟨f, hf⟩
        rw [Fin.sum_univ_succ] at hf
        have hb : (f 0)^2 ≤ 23716 := by omega
        refine ⟨f 0, by nlinarith, by omega, (ih _ (by omega)).mpr ?_⟩
        refine ⟨fun i => f i.succ, ?_⟩
        change (∑ i : Fin k, (f i.succ)^2) = n - (f 0)^2
        omega
  have ble (x y : ℕ) (hx : x ≤ 23716) (hy : y ≤ 23716)
      (he : ∀ k : Fin 4, (table k).testBit x = (table k).testBit y) : c x ≤ c y := by
    by_cases h : c y < 4
    · have hy' := (th _ _ hy).mpr (represents_c y)
      have hx' := (he ⟨c y,h⟩).trans hy'
      exact Nat.sInf_le ((th _ _ hx).mp hx')
    · exact (c_le_four x).trans (by omega)
  have pad (x k : ℕ) (h : c x ≤ k) : ∃ f : Fin k → ℕ, ∑ i, (f i)^2 = x := by
    induction k, h using Nat.le_induction with
    | base => exact represents_c x
    | succ k _ ih =>
      obtain ⟨f,hf⟩ := ih
      exact ⟨Fin.cons 0 f, by simp [Fin.sum_univ_succ,hf]⟩
  have agree (x y : ℕ) (hx : x ≤ 23716) (hy : y ≤ 23716)
      (he : c x = c y) (k : Fin 4) : (table k).testBit x = (table k).testBit y := by
    apply Bool.eq_iff_iff.mpr
    rw [th _ _ hx,th _ _ hy]
    exact ⟨fun h => pad y _ (he ▸ c_le h),fun h => pad x _ (he.symm ▸ c_le h)⟩
  let scan := fun (a z n : ℕ) =>
    Nat.rec (motive := fun _ => ℕ) a (fun i v =>
      if ∀ k : Fin 4, (table k).testBit (v+1) = (table k).testBit (z+i+1)
      then v+1 else v) n
  let packed : ℕ := 0x18601860184e182417fe17d417c317c317c317a417711745172817281728170a16e216b6168f168f168f16831651162415f915f815f815db15be15911566156315631553152414fb14d114d014d014b1148c1466143f143f143f142513fa13d113b013b013a11380135b133513231323131512e812c4129912981298127e12541226120f120f120f11eb11bb1189118811881174114411161103110310f210ce10a3108010801073105010240fff0fff0ffe0fd50fb40f810f800f800f5e0f320f060f030f030edb0eb90e890e880e880e660e350e0f0e0f0e0e0de40db50d860d5a0d260d230d230d010cd30cb00cb00c9e0c720c4e0c3f0c3f0c160bef0bd00bd00bc30b960b6e0b630b540b2a0b0b0af80af80ada0ab30a8f0a8f0a790a4d0a280a280a1b09f209c609c309b9098a09640960095b092a08ff08ff08e208be08a008a00882085b08430842081607f307e807da07ae078f078f0774074407380734070206e306e306c4069306900672064e063f0631060605f005e605b505a30591056f055805500523050f04fe04da04c804b404860483045e0440043b040e03ff03e403c003bb038e038303620348032e030f02fe02d802d302a602a30273026b023f0233021001fa01e301c301b6018f0173015e01430124010e00f200db00c3009000720053003b00210001
  let packed' : ℕ := 0x18611831180117ce17c317c317bf1792176a173e172817281721170216db16b1168f168f168f16801655162315f815f815f815db15b91589156615631563153e151e14f614d314d014d014be14921465143f143f143f1434140413d613ae1376134413231323132112f612d412aa1298129812861261123b1210120f120f11f611d011a41188118811881163113611041103110110e610bb1092108010801074104c10220fff0fff0ff60fcd0fa30f800f800f740f4e0f2b0f040f030f030ede0eb40e8d0e880e7e0e5b0e3b0e100e0f0e0f0de40dbe0d980d980d980d740d410d230d230d0e0ce60cc30cb00cb00c940c690c400c3f0c360c120beb0bd00bd00bbe0b950b640b630b5b0b2c0b090af80af80adb0aae0a8f0a8f0a810a560a280a280a2009f209c409c309c3099209640960095109260900
  let cut := fun r : ℕ => (packed >>> (16*r)) % 65536
  let alt := fun r : ℕ => (packed' >>> (16*r)) % 65536
  have checked : ∀ r : Fin 246, scan (cut r) (4 + 96*r.val) 96 = cut (r.val+1) := by
    unfold scan cut packed table addSq
    decide +kernel
  have checked' : ∀ r : Fin 155, scan (alt r) (8836 + 96*r.val) 96 = alt (r.val+1) := by
    unfold scan alt packed' table addSq
    decide +kernel
  have short : scan 2209 8649 187 = 2304 := by
    unfold scan table addSq
    decide +kernel
  have last : scan (cut 246) 23620 95 = 6240 := by
    unfold scan cut packed table addSq
    decide +kernel
  refine assemble table scan cut alt ble (fun _ _ => rfl) (fun _ _ _ => rfl) agree
    checked checked' short last ?_ ?_ ?_ ?_
  all_goals first | unfold cut packed; decide +kernel | unfold alt packed'; decide +kernel

lemma splice {a b d u w : ℕ} (hab : a ≤ b) (hbd : b ≤ d)
    {f g : ℕ → ℕ} (start : u ≤ f a) (bridge : f b ≤ g b) (last : g d ≤ w)
    (left : ∀ i, a ≤ i → i < b → f i < f (i+1) ∧ c (f (i+1)) = c (i+1))
    (right : ∀ i, b ≤ i → i < d → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) :
    ∃ t : ℕ → ℕ, u ≤ t a ∧ t d ≤ w ∧
      ∀ i, a ≤ i → i < d → t i < t (i+1) ∧ c (t (i+1)) = c (i+1) := by
  refine ⟨fun i => if i ≤ b then f i else g i,by simpa only [if_pos hab],?_,?_⟩
  · dsimp
    split
    next h => obtain rfl := le_antisymm h hbd; exact bridge.trans last
    next => exact last
  intro i hi hid
  dsimp
  by_cases h : i < b
  · rw [if_pos h.le, if_pos (show i+1 ≤ b from h)]
    exact left i hi h
  rw [if_neg (show ¬ i+1 ≤ b by omega)]
  obtain ⟨l,cg⟩ := right i (by omega) hid
  refine ⟨?_,cg⟩
  split
  next hh =>
    have eq : i=b := by omega
    subst i
    exact bridge.trans_lt l
  next => exact l

lemma scaled (i : ℕ) : 4*i < 4*(i+1) ∧ c (4*(i+1)) = c (i+1) :=
  ⟨by omega,c_four_mul _⟩

lemma base_path (i : ℕ) (hi : 1 ≤ i) :
    seq 4 (i-1) < seq 4 (i+1-1) ∧ c (seq 4 (i+1-1)) = c (i+1) := by
  rw [Nat.add_sub_cancel]
  exact ⟨(base_step arithmetic i hi).1,(base_step arithmetic i hi).2.1⟩

/-- Backwards through a finite horizon, take the greatest rank from
which one can still meet the best endpoint of the shorter word.
A failure at the left gives a tight increasing cut at every block. -/
theorem late (two : H2) (j : ℕ) (hj : 48 ≤ j) (pref : seq 4 (j^2-1) ≤ (2*j-1)^2)
    (block : ∃ g : ℕ → ℕ, (2*j-1)^2 ≤ g (j^2) ∧ g ((j+1)^2) ≤ (2*j)^2 ∧
      ∀ i, j^2 ≤ i → i < (j+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1)) :
    ∃ m > j+1, ∃ f : ℕ → ℕ, (2*j)^2 ≤ f (j^2) ∧
      (∀ i, j^2 ≤ i → i < m^2 → f i < f (i+1) ∧ c (f (i+1)) = c (i+1)) ∧
      ∀ v : ℕ → ℕ, (2*j)^2 ≤ v ((j+1)^2) →
        (∀ i, (j+1)^2 ≤ i → i < m^2 → v i < v (i+1) ∧ c (v (i+1)) = c (i+1)) →
        f (m^2) ≤ v (m^2) := by
  classical
  obtain ⟨m,hm,breaks⟩ := two j hj pref block
  let T := {w : ℕ | ∃ v : ℕ → ℕ, (2*j)^2 ≤ v ((j+1)^2) ∧ v (m^2) ≤ w ∧
    ∀ i, (j+1)^2 ≤ i → i < m^2 → v i < v (i+1) ∧ c (v (i+1)) = c (i+1)}
  let w := sInf T
  let P := fun k r : ℕ => ∃ f : ℕ → ℕ, r^2 ≤ f (k^2) ∧ f (m^2) ≤ w ∧
    ∀ i, k^2 ≤ i → i < m^2 → f i < f (i+1) ∧ c (f (i+1)) = c (i+1)
  have ok : T.Nonempty :=
    ⟨4*m^2, fun i => 4*i, by dsimp; nlinarith, le_rfl, fun i _ _ => scaled i⟩
  have base : P j (2*j-1) := by
    obtain ⟨v,hv,hend,vs⟩ := (show w ∈ T from Nat.sInf_mem ok)
    obtain ⟨g,hg,hg',gs⟩ := block
    exact splice (Nat.pow_le_pow_left (Nat.le_succ j) 2) (Nat.pow_le_pow_left hm.le 2)
      hg (hg'.trans hv) hend gs vs
  suffices done : P j (2*j) by
    obtain ⟨f,hf,hw,fs⟩ := done
    exact ⟨m,hm,f,hf,fs,fun v hv vs => hw.trans
      (Nat.sInf_le (show v (m^2) ∈ T from ⟨v,hv,le_rfl,vs⟩))⟩
  by_contra fail
  have ceiling (k r) (hk : j ≤ k) (hkm : k ≤ m) (hr : P k r) : r < 2*k := by
    by_contra! hh
    apply fail
    obtain ⟨f,hf,hend,fs⟩ := hr
    refine splice (f:=fun i => 4*i) (Nat.pow_le_pow_left hk 2)
      (Nat.pow_le_pow_left hkm 2) (by nlinarith) ?_ hend (fun i _ _ => scaled i) fs
    exact le_trans (by nlinarith [Nat.pow_le_pow_left hh 2] : 4*k^2 ≤ r^2) hf
  let y := fun k => Nat.findGreatest (P k) (2*k)
  have bound (k r) (hk : j ≤ k) (hkm : k ≤ m) (hr : P k r) : r ≤ y k :=
    Nat.le_findGreatest (ceiling k r hk hkm hr).le hr
  have state (k) (hk : j ≤ k) (hkm : k ≤ m) : k+j-1 ≤ y k ∧ P k (y k) := by
    induction k, hk using Nat.le_induction with
    | base =>
      have l := bound j _ le_rfl hkm base
      exact ⟨by omega,Nat.findGreatest_spec (P := P j) (by omega : 2*j-1 ≤ 2*j) base⟩
    | succ k hk ih =>
      obtain ⟨l,f,hf,hend,fs⟩ := ih (by omega)
      have step : k^2 < (k+1)^2 := Nat.pow_lt_pow_left (Nat.lt_succ_self k) (by decide)
      have up := Nat.pow_le_pow_left hkm 2
      have strict (i) (hi : k^2 ≤ i) (hi' : i ≤ m^2) : (y k)^2 ≤ f i := by
        induction i, hi using Nat.le_induction with
        | base => exact hf
        | succ i hi ih => exact (ih (by omega)).trans (fs i hi (by omega)).1.le
      obtain ⟨a,b⟩ := fs ((k+1)^2-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ (k+1)^2)] at a b
      have fit : P (k+1) (y k+1) :=
        ⟨f,clearance _ _ _ (Nat.succ_pos k) b
          ((strict _ (by omega) (by omega)).trans_lt a),hend,
          fun i hi hi' => fs i (step.le.trans hi) hi'⟩
      have l' := bound _ _ (by omega) hkm fit
      exact ⟨by omega,Nat.findGreatest_spec (P := P (k+1))
        (ceiling _ _ (by omega) hkm fit).le fit⟩
  have tight (k) (hk : j ≤ k) (hkm : k ≤ m) : y k < 2*k :=
    ceiling k _ hk hkm (state k hk hkm).2
  have first : y j = 2*j-1 := by
    have := (state j le_rfl (by omega)).1
    have := tight j le_rfl (by omega)
    omega
  have blocks (k) (hk : j ≤ k) (hkm : k < m) :
      y k < y (k+1) ∧ ∃ g : ℕ → ℕ,
      (y k)^2 ≤ g (k^2) ∧ g ((k+1)^2) ≤ (y (k+1))^2 ∧
      ∀ i, k^2 ≤ i → i < (k+1)^2 → g i < g (i+1) ∧ c (g (i+1)) = c (i+1) := by
    obtain ⟨f,hf,hend,fs⟩ := (state k hk hkm.le).2
    have step : k^2 < (k+1)^2 := Nat.pow_lt_pow_left (Nat.lt_succ_self k) (by decide)
    have up := Nat.pow_le_pow_left (show k+1 ≤ m from hkm) 2
    have strict (i) (hi : k^2 ≤ i) (hi' : i ≤ m^2) : (y k)^2 ≤ f i := by
      induction i, hi using Nat.le_induction with
      | base => exact hf
      | succ i hi ih => exact (ih (by omega)).trans (fs i hi (by omega)).1.le
    obtain ⟨a,b⟩ := fs ((k+1)^2-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ (k+1)^2)] at a b
    have last : f ((k+1)^2) ≤ (y (k+1))^2 := by
      by_contra! bad
      have h : P (k+1) (y (k+1)+1) :=
        ⟨f,clearance _ _ _ (Nat.succ_pos k) b bad,hend,
          fun i hi hi' => fs i (step.le.trans hi) hi'⟩
      exact (Nat.not_succ_le_self _) (bound _ _ (by omega) hkm h)
    have lt := ((strict _ (by omega) (by omega)).trans_lt a).trans_le last
    exact ⟨by nlinarith, f,hf,last,fun i hi hi' => fs i hi (hi'.trans_le up)⟩
  obtain ⟨k,hk,hkm,g,hg,hg',gs⟩ :=
    breaks y first (fun k hk hkm => ⟨(state k hk hkm).1,tight k hk hkm⟩) blocks
  obtain ⟨f,hf,hend,fs⟩ := (state (k+1) (by omega) hkm).2
  have bigger : P k (y k+1) := splice (Nat.pow_le_pow_left (Nat.le_succ k) 2)
    (Nat.pow_le_pow_left (show k+1 ≤ m from hkm) 2) hg (hg'.trans hf) hend gs fs
  exact (Nat.not_succ_le_self _) (bound _ _ hk hkm.le bigger)

/-- The bound from the negative scan is attained, even with a start
at 70² on input 35². -/
theorem exact_base : seq 4 6240 = 23716 := by
  obtain ⟨p,hp,hp',ps⟩ := finite_matches.2
  have early : seq 4 (1225-1) ≤ 4900 :=
    (base_step arithmetic 1224 (by decide)).2.2
  exact le_antisymm ((follow 1225 6241 (by decide) (by decide) p (early.trans hp) ps).trans hp')
    checkpoints.1

/-- No extra hypothesis for j ≤ 35. Take the common horizon 79. -/
lemma early_match (j : ℕ) (hj : j ≤ 35) :
    ∃ f : ℕ → ℕ, (2*j)^2 ≤ f (j^2) ∧ f (79^2) ≤ seq 4 (79^2-1) ∧
      ∀ i, j^2 ≤ i → i < 79^2 → f i < f (i+1) ∧ c (f (i+1)) = c (i+1) := by
  obtain ⟨p,hp,hp',ps⟩ := finite_matches.2
  exact splice (f:=fun i => 4*i) (b:=1225)
    (Nat.pow_le_pow_left hj 2) (by decide) (by nlinarith) hp
    (hp'.trans checkpoints.1) (fun i _ _ => scaled i) ps

lemma needed (goal : OMA.R_oeis_a159629_R1_H2_R1_H1_R1.H2) : H1 := by
  obtain ⟨lo,pref,block,v,hv,hend,vs⟩ := checkpoints
  have path (i) (hi : 1 ≤ i) (_ : i < 47^2) := base_path i hi
  obtain ⟨m,hm,f,hf,fs,least⟩ := goal 47 (by decide)
    ⟨fun i => seq 4 (i-1),le_rfl,pref,path⟩ block
  have a : 2304 ≤ m^2 := Nat.pow_le_pow_left hm.le 2
  by_cases h : m ≤ 79
  · have b : m^2 ≤ 6241 := Nat.pow_le_pow_left h 2
    have cross := least v hv (fun i hi hi' => vs i hi (hi'.trans_le b))
    exact ⟨79,le_rfl,splice (by omega : 2209 ≤ m^2) b hf cross (hend.trans lo) fs
      (fun i hi hi' => vs i (a.trans hi) hi')⟩
  · have b : 6241 ≤ m^2 := Nat.pow_le_pow_left (show 79 ≤ m by omega) 2
    obtain ⟨g,hg,hg',gs⟩ := splice (g:=fun i => seq 4 (i-1)) (by decide : 2304 ≤ 6241) b
      hv (hend.trans lo) le_rfl vs (fun i hi _ => base_path i (by omega))
    exact ⟨m,by omega,f,hf,(least g hg gs).trans hg',fs⟩

theorem main : H1 → H2 → OMA.R_oeis_a159629_R1_H2_R1_H1_R1.H2 := by
  intro one two j hj pre block
  obtain ⟨p,hp,hend,ps⟩ := pre
  have b : 1 ≤ j^2 := Nat.one_le_pow _ _ hj
  have pref := (follow 1 (j^2) le_rfl b p hp ps).trans hend
  by_cases h : 48 ≤ j
  · exact late two j h pref block
  obtain ⟨g,hg,hg',gs⟩ := block
  have l := Nat.pow_le_pow_left (Nat.le_succ j) 2
  have low := (follow _ _ b l g (pref.trans hg) gs).trans hg'
  have reach : ∃ m ≥ 79, ∃ f : ℕ → ℕ, (2*j)^2 ≤ f (j^2) ∧ f (m^2) ≤ seq 4 (m^2-1) ∧
      ∀ i, j^2 ≤ i → i < m^2 → f i < f (i+1) ∧ c (f (i+1)) = c (i+1) := by
    by_cases small : j ≤ 35
    · exact ⟨79,le_rfl,early_match j small⟩
    obtain ⟨m,hm,f,hf,hf',fs⟩ := one
    have ab : j^2 ≤ 2209 := Nat.pow_le_pow_left (show j ≤ 47 by omega) 2
    have bd : 2209 ≤ m^2 := Nat.pow_le_pow_left (show 47 ≤ m by omega) 2
    exact ⟨m,hm,splice (f:=fun i => 4*i) ab bd (by nlinarith) hf hf'
      (fun i _ _ => scaled i) fs⟩
  obtain ⟨m,hm,f,hf,hf',fs⟩ := reach
  exact ⟨m,by omega,f,hf,fs,fun v hv vs => hf'.trans
    (follow _ _ (b.trans l) (Nat.pow_le_pow_left (by omega : j+1 ≤ m) 2) v (low.trans hv) vs)⟩

/-- Conversely, any unbroken sequence of tight cuts separates the
two words. This proves necessity at the same horizon as the match. -/
lemma tail_needed (goal : OMA.R_oeis_a159629_R1_H2_R1_H1_R1.H2) : H2 := by
  intro j hj pref block
  obtain ⟨m,hm,f,hf,fs,least⟩ := goal j (by omega)
    ⟨fun i => seq 4 (i-1),le_rfl,pref,fun i hi _ => base_path i hi⟩ block
  refine ⟨m,hm,?_⟩
  intro y first bounds blocks
  by_contra no
  have high (k) (hk : j ≤ k) (hkm : k ≤ m) : (y k+1)^2 ≤ f (k^2) := by
    induction k,hk using Nat.le_induction with
    | base => rwa [first,Nat.sub_add_cancel (by omega : 1 ≤ 2*j)]
    | succ k hk ih =>
      have lo := Nat.pow_le_pow_left hk 2
      have hi := Nat.pow_le_pow_left hkm 2
      have step : k^2 < (k+1)^2 := Nat.pow_lt_pow_left (Nat.lt_succ_self k) (by decide)
      have strict : (y (k+1))^2 < f ((k+1)^2) := by
        by_contra! bad
        exact no ⟨k,hk,hkm,f,ih (by omega),bad,fun i hi₁ hi₂ => fs i (lo.trans hi₁) (hi₂.trans_le hi)⟩
      have col := (fs ((k+1)^2-1) (by omega) (by omega)).2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ (k+1)^2)] at col
      exact clearance _ _ _ (Nat.succ_pos k) col strict
  have chain (k) (hk : j+1 ≤ k) (hkm : k ≤ m) :
      ∃ v : ℕ → ℕ, (2*j)^2 ≤ v ((j+1)^2) ∧ v (k^2) ≤ (y k)^2 ∧
        ∀ i, (j+1)^2 ≤ i → i < k^2 → v i < v (i+1) ∧ c (v (i+1)) = c (i+1) := by
    induction k,hk using Nat.le_induction with
    | base =>
      have l := (bounds (j+1) (by omega) hkm).1
      exact ⟨fun _ => (2*j)^2,le_rfl,Nat.pow_le_pow_left (by omega) 2,
        fun _ hi hi' => False.elim (by omega)⟩
    | succ k hk ih =>
      obtain ⟨p,hp,hend,ps⟩ := ih (by omega)
      obtain ⟨_,g,hg,hg',gs⟩ := blocks k (by omega) hkm
      exact splice (Nat.pow_le_pow_left hk 2) (Nat.pow_le_pow_left (Nat.le_succ k) 2)
        hp (hend.trans hg) hg' ps gs
  obtain ⟨v,hv,hv',vs⟩ := chain m hm.le le_rfl
  have bad := (high m (by omega) le_rfl).trans ((least v hv vs).trans hv')
  exact (Nat.pow_lt_pow_left (Nat.lt_succ_self (y m)) (by decide : 2 ≠ 0)).not_ge bad

theorem characterization : OMA.R_oeis_a159629_R1_H2_R1_H1_R1.H2 ↔ H1 ∧ H2 :=
  ⟨fun h => ⟨needed h,tail_needed h⟩, fun h => main h.1 h.2⟩

end OMA.R_oeis_a159629_R1_H2_R1_H1_R1_H2_R1
