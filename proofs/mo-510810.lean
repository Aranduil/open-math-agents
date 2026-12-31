import OMAStatements.S_mo_510810

namespace OMA.Mo510810
-- g is the increment. F advances a triple, Bd bounds its coordinates,
-- and cs casts the coordinates to ZMod. R denotes reachability.
-- e0, ev1, o0 and o1 classify the increment by parity.
-- E and O are the even and odd return maps. L and M are the corresponding low maps.
-- runE and runO certify whole strides, and endE and endO finish the return.

open S_mo_510810

alias pE := Prod.mk.injEq
alias tA := true_and
alias aT := and_true

def g (m b c : ℕ) : ℕ := if marked m b c then 0 else 1

def F (m : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (s.2.1, s.2.2, (s.1 + g m s.2.1 s.2.2) % m)

def Bd (m : ℕ) (s : ℕ × ℕ × ℕ) : Prop :=
  s.1 < m ∧ s.2.1 < m ∧ s.2.2 < m

def cs (m : ℕ) (s : ℕ × ℕ × ℕ) : ZMod m × ZMod m × ZMod m :=
  (s.1, s.2.1, s.2.2)

lemma fB {m : ℕ} {s : ℕ × ℕ × ℕ} (hs : Bd m s) :
    Bd m (F m s) :=
  ⟨hs.2.1, hs.2.2, Nat.mod_lt _ (Nat.zero_lt_of_lt hs.1)⟩

lemma cF {m : ℕ} [NeZero m] {s : ℕ × ℕ × ℕ} (hs : Bd m s) :
    cs m (F m s) = step m (cs m s) := by
  rcases s with ⟨a, b, c⟩
  rcases hs with ⟨ha, hb, hc⟩
  change a < m at ha
  change b < m at hb
  change c < m at hc
  simp only [F, cs, ZMod.natCast_mod, Nat.cast_add, step, ZMod.val_natCast,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]
  by_cases h : marked m b c <;> simp [g, h]

lemma fiB {m : ℕ} {s : ℕ × ℕ × ℕ} (hs : Bd m s) (k : ℕ) :
    Bd m ((F m)^[k] s) := by
  induction k with
  | zero => exact hs
  | succ k ih => rw [Function.iterate_succ_apply']; exact fB ih

lemma ci {m : ℕ} [NeZero m] {s : ℕ × ℕ × ℕ} (hs : Bd m s) (k : ℕ) :
    cs m ((F m)^[k] s) = (step m)^[k] (cs m s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      cF (fiB hs k), ih]

-- The appended coordinate recovers the dropped coordinate.
lemma injS (m : ℕ) : Function.Injective (step m) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have hbc : (b, c) = (b', c') := by
    simpa [step, apply_ite (λ (v : ZMod m × ZMod m × ZMod m) => (v.1, v.2.1))]
      using congrArg (λ (v : ZMod m × ZMod m × ZMod m) => (v.1, v.2.1)) h
  obtain ⟨hb, hc⟩ := Prod.mk.inj hbc
  subst b'
  subst c'
  by_cases hm : marked m b.val c.val <;> simpa [step, hm] using h

lemma e0 {h b c : ℕ} (hb : b < 2 * h := by omega) (hc : c < 2 * h := by omega) :
    g (2 * h) b c = 0 ↔ (b < h ∧ h ≤ c) ∨ (h < b ∧ b + c + 1 = 2 * h) := by
  have d : (2 * h) / 2 = h := by omega
  have r : (2 * h) % 2 ≠ 1 := by omega
  unfold g marked
  simp only [d, r, false_and, if_false, hb, hc, and_true, true_and]
  split <;> rename_i H <;> simp_all <;> omega

lemma o0 {h b c : ℕ} (hb : b < 2 * h + 1 := by omega) (hc : c < 2 * h + 1 := by omega) :
    g (2 * h + 1) b c = 0 ↔
      ¬ (b = 0 ∧ c = h) ∧
        ((b = 2 * h ∧ c = h) ∨ (b < h ∧ h ≤ c) ∨ (h < b ∧ b + c = 2 * h)) := by
  have d : (2 * h + 1) / 2 = h := by omega
  have r : (2 * h + 1) % 2 = 1 := by omega
  unfold g marked
  simp only [d, r, true_and, hb, hc, and_true]
  split <;> rename_i H
  · simp [H]
  · split <;> rename_i G
    · simp_all
    · split <;> rename_i J <;> simp_all <;> omega

lemma g1 (m b c : ℕ) : g m b c = 1 ↔ ¬ g m b c = 0 := by
  unfold g
  split <;> simp

lemma ev1 {h b c : ℕ} (hb : b < 2 * h := by omega) (hc : c < 2 * h := by omega) :
    g (2 * h) b c = 1 ↔ ¬ ((b < h ∧ h ≤ c) ∨ (h < b ∧ b + c + 1 = 2 * h)) :=
  (g1 _ _ _).trans (not_congr (e0 hb hc))

lemma o1 {h b c : ℕ} (hb : b < 2 * h + 1 := by omega) (hc : c < 2 * h + 1 := by omega) :
    g (2 * h + 1) b c = 1 ↔ ¬ (¬ (b = 0 ∧ c = h) ∧
        ((b = 2 * h ∧ c = h) ∨ (b < h ∧ h ≤ c) ∨ (h < b ∧ b + c = 2 * h))) :=
  (g1 _ _ _).trans (not_congr (o0 hb hc))

def R (m : ℕ) (s t : ℕ × ℕ × ℕ) : Prop :=
  ∃ k : ℕ, (F m)^[k] s = t

lemma R.refl (m : ℕ) (s : ℕ × ℕ × ℕ) : R m s s := ⟨0, rfl⟩

lemma R.trans {m : ℕ} {r s t : ℕ × ℕ × ℕ} (h₁ : R m r s) (h₂ : R m s t) :
    R m r t := by
  obtain ⟨k, hk⟩ := h₁
  obtain ⟨l, hl⟩ := h₂
  exact ⟨l + k, by rw [Function.iterate_add_apply, hk, hl]⟩

lemma rS {m a b c d : ℕ} (hd : g m b c = d) (h : a + d < m) :
    R m (a, b, c) (b, c, a + d) :=
  ⟨1, by simp [F, hd, Nat.mod_eq_of_lt h]⟩

lemma rd {m a b c : ℕ} (hd : g m b c = 1) (h : a + 1 = m) :
    R m (a, b, c) (b, c, 0) :=
  ⟨1, by simp [F, hd, h]⟩

lemma rb {m a b c u v w k : ℕ}
    (cert : ∀ i < k,
      let A := a + i * u
      let B := b + i * v
      let C := c + i * w
      g m B C = u ∧ A + u < m ∧
      g m C (A + u) = v ∧ B + v < m ∧
      g m (A + u) (B + v) = w ∧ C + w < m) :
    R m (a, b, c) (a + k * u, b + k * v, c + k * w) := by
  induction k with
  | zero => simpa using R.refl m (a, b, c)
  | succ k ih =>
    obtain ⟨hu, hau, hv, hbv, hw, hcw⟩ := cert k (Nat.lt_succ_self _)
    exact (ih (λ i hi ↦ cert i (Nat.lt_succ_of_lt hi))).trans
      ((rS hu hau).trans ((rS hv hbv).trans
        (by simpa [Nat.succ_mul, add_assoc] using rS hw hcw)))


/- A drop is an increment that sends the first coordinate from m-1 to zero. Between drops the sum increases at every increment. Three consecutive rotations would require a triangle of marked pairs. -/

def br {m : ℕ} (s : ZMod m × ZMod m × ZMod m) : ℕ × ℕ × ℕ :=
  (s.1.val, s.2.1.val, s.2.2.val)

lemma bc {m : ℕ} [NeZero m] {s : ℕ × ℕ × ℕ} (hs : Bd m s) :
    br (cs m s) = s := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨ha, hb, hc⟩ := hs
  simp [br, cs, ZMod.val_natCast, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

lemma brB {m : ℕ} [NeZero m] (s : ZMod m × ZMod m × ZMod m) :
    Bd m (br s) :=
  ⟨ZMod.val_lt _, ZMod.val_lt _, ZMod.val_lt _⟩

lemma cb {m : ℕ} [NeZero m] (s : ZMod m × ZMod m × ZMod m) :
    cs m (br s) = s := by
  obtain ⟨a, b, c⟩ := s
  simp [cs, br]

lemma R.symm {m : ℕ} [NeZero m] {s t : ℕ × ℕ × ℕ}
    (hs : Bd m s) (ht : Bd m t) (hst : R m s t) :
    R m t s := by
  obtain ⟨k, hk⟩ := hst
  let start := cs m s
  let period := Function.minimalPeriod (step m) start
  have hp : 0 < period := Function.minimalPeriod_pos_of_mem_periodicPts
    ((injS m).mem_periodicPts start)
  let r := k % period
  have hr : r < period := Nat.mod_lt _ hp
  have hv : (step m)^[r] start = cs m t := by
    change (step m)^[k % Function.minimalPeriod (step m) start] start = _
    rw [Function.iterate_mod_minimalPeriod_eq, ← ci hs, hk]
  refine ⟨period - r, ?_⟩
  have hu : cs m ((F m)^[period - r] t) = cs m s := by
    rw [ci ht, ← hv, ← Function.iterate_add_apply, Nat.sub_add_cancel hr.le]
    exact Function.iterate_minimalPeriod
  have hr' := congrArg br hu
  rw [bc (fiB ht _), bc hs] at hr'
  exact hr'

def NT (m : ℕ) : Prop :=
  ∀ a b c : ℕ, a < m → b < m → c < m →
    g m b c = 1 ∨ g m c a = 1 ∨ g m a b = 1

lemma ntE (h : ℕ) : NT (2 * h) := by
  intro a b c ha hb hc
  rw [ev1 hb hc, ev1 hc ha, ev1 ha hb]
  omega

lemma ntO (h : ℕ) (hh : 0 < h) : NT (2 * h + 1) := by
  intro a b c ha hb hc
  rw [o1 hb hc, o1 hc ha, o1 ha hb]
  omega

lemma g0 {m b c : ℕ} (hu : g m b c ≠ 1) : g m b c = 0 := by
  by_contra hh
  exact hu ((g1 m b c).2 hh)

def hM (s : ℕ × ℕ × ℕ) : ℕ := s.1 + s.2.1 + s.2.2

lemma rn {m : ℕ} (hm : NT m) {s : ℕ × ℕ × ℕ}
    (hs : Bd m s) :
    ∃ a b c : ℕ, a < m ∧ b < m ∧ c < m ∧ g m b c = 1 ∧
      a + b + c = hM s ∧ R m s (a,b,c) := by
  obtain ⟨a,b,c⟩ := s
  obtain ⟨ha,hb,hc⟩ := hs
  change a < m at ha
  change b < m at hb
  change c < m at hc
  rcases hm a b c ha hb hc with H | H | H
  · exact ⟨a,b,c,ha,hb,hc,H,rfl,R.refl _ _⟩
  · by_cases J : g m b c = 1
    · exact ⟨a,b,c,ha,hb,hc,J,rfl,R.refl _ _⟩
    · have r : R m (a,b,c) (b,c,a) := by
        simpa only [Nat.add_zero] using rS (g0 J) (d := 0)
          (a := a) (by simpa only [Nat.add_zero] using ha)
      exact ⟨b,c,a,hb,hc,ha,H,by simp [hM]; omega,r⟩
  · by_cases J : g m b c = 1
    · exact ⟨a,b,c,ha,hb,hc,J,rfl,R.refl _ _⟩
    · have r : R m (a,b,c) (b,c,a) := by
        simpa only [Nat.add_zero] using rS (g0 J) (d := 0)
          (a := a) (by simpa only [Nat.add_zero] using ha)
      by_cases K : g m c a = 1
      · exact ⟨b,c,a,hb,hc,ha,K,by simp [hM]; omega,r⟩
      · have t : R m (b,c,a) (c,a,b) := by
          simpa only [Nat.add_zero] using rS (g0 K) (d := 0)
            (a := b) (by simpa only [Nat.add_zero] using hb)
        exact ⟨c,a,b,hc,ha,hb,H,by simp [hM]; omega,r.trans t⟩

lemma rp {m : ℕ} (hm : NT m) {s : ℕ × ℕ × ℕ}
    (hs : Bd m s) :
    ∃ p q : ℕ, p < m ∧ q < m ∧ g m p q = 1 ∧ R m s (p,q,0) := by
  suffices ∀ d s, Bd m s → 3 * m - hM s = d →
      ∃ p q : ℕ, p < m ∧ q < m ∧ g m p q = 1 ∧ R m s (p,q,0) from
    this (3 * m - hM s) s hs rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro s hs hd
    obtain ⟨a,b,c,ha,hb,hc,hu,he,hr⟩ := rn hm hs
    by_cases H : a + 1 = m
    · exact ⟨b,c,hb,hc,hu,hr.trans (rd hu H)⟩
    · have hak : a + 1 < m := by omega
      have bh : Bd m (b,c,a+1) := ⟨hb,hc,hak⟩
      have small : 3 * m - hM (b,c,a+1) < d := by
        simp only [hM]
        omega
      obtain ⟨p,q,hp,hq,hu',hr'⟩ := ih _ small _ bh rfl
      exact ⟨p,q,hp,hq,hu',hr.trans ((rS hu hak).trans hr')⟩

/- The first two tables give the next post-drop pair. The last two tables give the next such pair with both entries below h. -/

def E (h p q : ℕ) : ℕ × ℕ :=
  let n := 2 * h - 1
  if p < h then
    if p = 0 ∧ q = 0 then (n, n)
    else if q = p + 1 then (n - q, n - q)
    else if p < q then (n - p, n + 1 - q)
    else if p = q then (n - p, n + 1 - p)
    else if p = h - 1 then (q, h - 1)
    else (n - p - 1, n - q)
  else if p = n then
    if q = n then (n, 1) else (q, 0)
  else
    let k := n - p
    if q < h then (q, k - if q < k then 1 else 0)
    else (q, k + if h < q ∧ n - q ≤ k then 1 else 0)

def O (h p q : ℕ) : ℕ × ℕ :=
  let n := 2 * h
  if p < h then
    if q = h then (h, n - 1)
    else if p = 0 ∧ q = 0 then (n, n)
    else if p = h - 1 then
      if q = h - 1 then (h + 1, h + 1) else (h, n - q - 2)
    else if q = h - 1 then
      if p = 0 then (h + 1, n) else (n + 1 - p, h + 2)
    else if q = 0 then (n - p, n)
    else if q = p + 1 then (n - q, n - q)
    else if p < q then (n - p, n + 1 - q)
    else (n - p - 1, n - q)
  else if p = n then
    if q = n then (n, 1) else (q, 0)
  else
    let k := n - p
    if q < h then (q, k - if q < k then 1 else 0)
    else if q = h then (h, k - 1)
    else if p = h then
      if q = n then (0, h) else (q + 1, h + 1)
    else if q = n ∧ p = h + 1 then (h, n)
    else (q, k + if n - q ≤ k then 1 else 0)

def L (h p q : ℕ) : ℕ × ℕ :=
  let n := h - 1
  if p = n then
    if q < n then (q, n) else (n - 1, n - 1)
  else if q < p then
    if p = n - 1 then (q, n - 1) else (p + 2, q)
  else if q = p then
    if p = 0 then (1, 0) else (p + 1, p - 1)
  else if q = p + 1 then
    if p = n - 1 then (n, n) else (p + 2, q)
  else (p, q - 2)

def M (h p q : ℕ) : ℕ × ℕ :=
  let n := h - 1
  if p = n then
    if q < n - 1 then (q + 1, n - 1)
    else if q = n - 1 then (n, n) else (n - 1, n)
  else if q = 0 then (p + 1, 0)
  else if p = n - 1 then
    if q < n then (q - 1, n) else (n - 2, n - 2)
  else if q = n then
    if p = 0 then (0, n - 1) else (p - 1, n - 2)
  else if q ≤ p + 1 then (p + 2, q)
  else (p, q - 2)

/- Even-modulus paths. Each block repeats three prescribed feedback bits and thus translates the three entries by the corresponding bits. The final step wraps to zero. -/

-- A stride records the three increments over a block of k complete rotations.
def strideOK (m a b c u v w k : ℕ) : Prop :=
  ∀ i < k,
      let A := a + i * u
      let B := b + i * v
      let C := c + i * w
      g m B C = u ∧ A + u < m ∧
      g m C (A + u) = v ∧ B + v < m ∧
      g m (A + u) (B + v) = w ∧ C + w < m

lemma runE (u v w k : ℕ) {m a b c : ℕ} {t : ℕ × ℕ × ℕ}
    (tail : R m (a + k * u, b + k * v, c + k * w) t)
    (cert : strideOK m a b c u v w k := by
      unfold strideOK
      intro i hi
      simp (disch := omega) only [ev1, e0]
      omega) : R m (a, b, c) t :=
  (rb cert).trans tail

lemma runE3 (u v w k : ℕ) {m a b c : ℕ} {t : ℕ × ℕ × ℕ}
    (tail : R m (a + k * u, b + k * v, c + k * w) t)
    (cert : strideOK m a b c u v w k := by
      unfold strideOK
      intro i hi
      simp (disch := omega) only [ev1]
      omega) : R m (a, b, c) t :=
  (rb cert).trans tail

lemma endE {m a b c p q : ℕ}
    (hd : g m b c = 1 := by exact (ev1).2 (by omega))
    (h : a + 1 = m := by omega) (hb : b = p := by omega) (hc : c = q := by omega) :
    R m (a,b,c) (p,q,0) := hb ▸ hc ▸ rd hd h

lemma goalE (a b : ℕ) {h p q : ℕ} (path : R (2 * h) (p,q,0) (a,b,0))
    (dest : E h p q = (a,b) := by
      unfold E; dsimp only; split_ifs <;> simp only [pE, tA, aT] <;> first | omega | (constructor <;> omega)) :
    R (2 * h) (p,q,0) ((E h p q).1, (E h p q).2, 0) := by
  rw [dest]
  exact path

lemma runO (u v w k : ℕ) {m a b c : ℕ} {t : ℕ × ℕ × ℕ}
    (tail : R m (a + k * u, b + k * v, c + k * w) t)
    (cert : strideOK m a b c u v w k := by
      unfold strideOK
      intro i hi
      simp (disch := omega) only [o1, o0]
      omega) : R m (a, b, c) t :=
  (rb cert).trans tail

lemma runO3 (u v w k : ℕ) {m a b c : ℕ} {t : ℕ × ℕ × ℕ}
    (tail : R m (a + k * u, b + k * v, c + k * w) t)
    (cert : strideOK m a b c u v w k := by
      unfold strideOK
      intro i hi
      simp (disch := omega) only [o1]
      omega) : R m (a, b, c) t :=
  (rb cert).trans tail

lemma endO {m a b c p q : ℕ}
    (hd : g m b c = 1 := by exact (o1).2 (by omega))
    (h : a + 1 = m := by omega) (hb : b = p := by omega) (hc : c = q := by omega) :
    R m (a,b,c) (p,q,0) := hb ▸ hc ▸ rd hd h

lemma goalO (a b : ℕ) {h p q : ℕ} (path : R (2 * h + 1) (p,q,0) (a,b,0))
    (dest : O h p q = (a,b) := by
      unfold O; dsimp only; split_ifs <;> simp only [pE, tA, aT] <;> first | omega | (constructor <;> omega)) :
    R (2 * h + 1) (p,q,0) ((O h p q).1, (O h p q).2, 0) := by
  rw [dest]
  exact path

section
variable {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : g (2 * h) p q = 1)
include hh hp hq hu

lemma er_LLLL
    (h1 : p + q + 1 < 2 * h)
    (_h2 : p + 1 < h)
    (h3 : q < p)
    (h4 : p + 2 < h)
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (2 * h - (p + 2)) (2 * h - (q + 1)) ?_
  refine runE3 1 1 1 (h - (p + 1)) ?_
  refine runE 1 0 1 (p - (q)) ?_
  refine runE 1 0 0 (1) ?_
  refine runE 1 0 1 (q + 1) ?_
  refine runE 0 1 1 (p + 1 - (q)) ?_
  refine runE3 1 1 1 (h - (p + 2)) ?_
  exact endE

lemma er_LLLR
    (_h1 : p + q + 1 < 2 * h)
    (h2 : p + 1 < h)
    (h3 : q < p)
    (h4 : ¬ (p + 2 < h))
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (h) (h + p + 1 - (q)) ?_
  refine runE3 1 1 1 (1) ?_
  refine runE 1 0 1 (p - (q)) ?_
  refine runE 1 0 0 (1) ?_
  refine runE 1 0 1 (q + 1) ?_
  refine runE 0 1 1 (p + 1 - (q)) ?_
  exact endE

lemma er_LLRLL
    (h1 : p + q + 1 < 2 * h)
    (h2 : p + 1 < h)
    (_h3 : ¬ (q < p))
    (h4 : p + 1 < q)
    (h5 : q + 1 < h)
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (2 * h - (p + 1)) (2 * h - (q)) ?_
  refine runE3 1 1 1 (h - (q + 1)) ?_
  refine runE 1 1 0 (q - (p)) ?_
  refine runE 1 0 1 (p + 1) ?_
  refine runE 0 0 1 (1) ?_
  refine runE 1 0 1 (q - (p + 1)) ?_
  refine runE3 1 1 1 (h - (q)) ?_
  exact endE

lemma er_LLRLR
    (h1 : p + q + 1 < 2 * h)
    (h2 : p + 1 < h)
    (_h3 : ¬ (q < p))
    (h4 : p + 1 < q)
    (h5 : ¬ (q + 1 < h))
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (h + q - (p)) (h + 1) ?_
  refine runE 1 1 0 (q - (p)) ?_
  refine runE 1 0 1 (p + 1) ?_
  refine runE 0 0 1 (1) ?_
  refine runE 1 0 1 (q - (p + 1)) ?_
  refine runE3 1 1 1 (1) ?_
  exact endE

lemma er_LLRRLL
    (_h1 : p + q + 1 < 2 * h)
    (_h2 : p + 1 < h)
    (h3 : ¬ (q < p))
    (h4 : ¬ (p + 1 < q))
    (h5 : p < q)
    (h6 : q + 1 < h)
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (2 * h - (q + 1)) (2 * h - (q + 1)) ?_
  refine runE3 1 1 1 (h - (q + 1)) ?_
  refine runE 1 1 0 (1) ?_
  refine runE 1 0 1 (q + 1) ?_
  refine runE3 1 1 1 (h - (q + 1)) ?_
  exact endE

lemma er_LLRRLR
    (_h1 : p + q + 1 < 2 * h)
    (h2 : p + 1 < h)
    (h3 : ¬ (q < p))
    (h4 : ¬ (p + 1 < q))
    (h5 : p < q)
    (h6 : ¬ (q + 1 < h))
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (h) (h) ?_
  refine runE 1 1 0 (1) ?_
  refine runE 1 0 1 (h) ?_
  exact endE

lemma er_LLRRRL
    (_h1 : p + q + 1 < 2 * h)
    (h2 : p + 1 < h)
    (h3 : ¬ (q < p))
    (h4 : ¬ (p + 1 < q))
    (h5 : ¬ (p < q))
    (h6 : 0 < q)
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (2 * h - (q + 1)) (2 * h - (q)) ?_
  refine runE3 1 1 1 (h - (q + 1)) ?_
  refine runE 1 0 1 (q + 1) ?_
  refine runE 0 1 1 (1) ?_
  refine runE3 1 1 1 (h - (q + 1)) ?_
  exact endE

lemma er_LLRRRR
    (_h1 : p + q + 1 < 2 * h)
    (h2 : p + 1 < h)
    (h3 : ¬ (q < p))
    (h4 : ¬ (p + 1 < q))
    (h5 : ¬ (p < q))
    (h6 : ¬ (0 < q))
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (2 * h - (1)) (2 * h - (1)) ?_
  refine runE3 1 1 1 (h - (1)) ?_
  refine runE 1 0 1 (1) ?_
  refine runE 0 1 1 (1) ?_
  refine runE3 1 1 1 (h - (2)) ?_
  refine (rS ((ev1).2 (by omega)) (by omega)).trans ?_
  refine (rS ((ev1).2 (by omega)) (by omega)).trans ?_
  exact endE

lemma er_LRLL
    (_h1 : p + q + 1 < 2 * h)
    (h2 : ¬ (p + 1 < h))
    (h3 : 0 < q)
    (h4 : p + q + 2 < 2 * h)
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (q) (2 * h - (p + 2)) ?_
  refine runE 1 0 1 (2 * h - (p + q + 2)) ?_
  refine runE 1 0 0 (1) ?_
  refine runE 1 0 1 (q) ?_
  exact endE

lemma er_LRLRL
    (h1 : p + q + 1 < 2 * h)
    (_h2 : ¬ (p + 1 < h))
    (h3 : 0 < q)
    (h4 : ¬ (p + q + 2 < 2 * h))
    (h5 : q < p)
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (q) (q) ?_
  refine runE 1 0 0 (1) ?_
  refine runE 1 0 1 (q) ?_
  exact endE

lemma er_LRLRR
    (h1 : p + q + 1 < 2 * h)
    (h2 : ¬ (p + 1 < h))
    (_h3 : 0 < q)
    (h4 : ¬ (p + q + 2 < 2 * h))
    (h5 : ¬ (q < p))
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (h) (h + 1) ?_
  refine runE 1 0 1 (h) ?_
  refine runE 0 1 1 (1) ?_
  exact endE

lemma er_LRRL
    (h1 : p + q + 1 < 2 * h)
    (h2 : ¬ (p + 1 < h))
    (h3 : ¬ (0 < q))
    (h4 : p + 2 < 2 * h)
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (0) (2 * h - (p + 2)) ?_
  refine runE 1 0 1 (2 * h - (p + 2)) ?_
  refine runE 1 0 0 (1) ?_
  exact endE

lemma er_LRRR
    (h1 : p + q + 1 < 2 * h)
    (h2 : ¬ (p + 1 < h))
    (h3 : ¬ (0 < q))
    (h4 : ¬ (p + 2 < 2 * h))
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (0) (0) ?_
  refine runE 1 0 0 (1) ?_
  exact endE

lemma er_RLL
    (h1 : ¬ (p + q + 1 < 2 * h))
    (h2 : p < q)
    (h3 : q + 1 < 2 * h)
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (q) (2 * h - (p)) ?_
  refine runE 1 0 1 (2 * h - (q + 1)) ?_
  refine runE 0 0 1 (1) ?_
  refine runE 1 0 1 (q - (p)) ?_
  exact endE

lemma er_RLR
    (h1 : ¬ (p + q + 1 < 2 * h))
    (h2 : p < q)
    (h3 : ¬ (q + 1 < 2 * h))
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (q) (q + 1 - (p)) ?_
  refine runE 0 0 1 (1) ?_
  refine runE 1 0 1 (q - (p)) ?_
  exact endE

lemma er_RRLL
    (h1 : ¬ (p + q + 1 < 2 * h))
    (h2 : ¬ (p < q))
    (h3 : p + 1 < 2 * h)
    (h4 : q < p)
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (q) (2 * h - (p + 1)) ?_
  refine runE 1 0 1 (2 * h - (p + 1)) ?_
  exact endE

lemma er_RRLRL
    (_h1 : ¬ (p + q + 1 < 2 * h))
    (h2 : ¬ (p < q))
    (h3 : p + 1 < 2 * h)
    (h4 : ¬ (q < p))
    (h5 : h < q)
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (q) (2 * h - (q)) ?_
  refine runE 1 0 1 (2 * h - (q + 1)) ?_
  refine runE 0 0 1 (1) ?_
  exact endE

lemma er_RRLRR
    (h1 : ¬ (p + q + 1 < 2 * h))
    (h2 : ¬ (p < q))
    (_h3 : p + 1 < 2 * h)
    (h4 : ¬ (q < p))
    (h5 : ¬ (h < q))
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (q) (q - (1)) ?_
  refine runE 1 0 1 (q - (1)) ?_
  exact endE

lemma er_RRRL
    (_h1 : ¬ (p + q + 1 < 2 * h))
    (h2 : ¬ (p < q))
    (h3 : ¬ (p + 1 < 2 * h))
    (h4 : q < p)
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (q) (0) ?_
  exact endE

lemma er_RRRR
    (_h1 : ¬ (p + q + 1 < 2 * h))
    (h2 : ¬ (p < q))
    (h3 : ¬ (p + 1 < 2 * h))
    (h4 : ¬ (q < p))
    : R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  have hu' := (ev1 hp hq).mp hu
  refine goalE (q) (1) ?_
  refine runE 0 0 1 (1) ?_
  exact endE

end

lemma reach_evenReturn {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h)
    (hq : q < 2 * h) (hu : g (2 * h) p q = 1) :
    R (2 * h) (p, q, 0) ((E h p q).1, (E h p q).2, 0) := by
  by_cases h1 : p + q + 1 < 2 * h
  · by_cases h2 : p + 1 < h
    · by_cases h3 : q < p
      · by_cases h4 : p + 2 < h
        · exact er_LLLL hh hp hq hu h1 h2 h3 h4
        · exact er_LLLR hh hp hq hu h1 h2 h3 h4
      · by_cases h4 : p + 1 < q
        · by_cases h5 : q + 1 < h
          · exact er_LLRLL hh hp hq hu h1 h2 h3 h4 h5
          · exact er_LLRLR hh hp hq hu h1 h2 h3 h4 h5
        · by_cases h5 : p < q
          · by_cases h6 : q + 1 < h
            · exact er_LLRRLL hh hp hq hu h1 h2 h3 h4 h5 h6
            · exact er_LLRRLR hh hp hq hu h1 h2 h3 h4 h5 h6
          · by_cases h6 : 0 < q
            · exact er_LLRRRL hh hp hq hu h1 h2 h3 h4 h5 h6
            · exact er_LLRRRR hh hp hq hu h1 h2 h3 h4 h5 h6
    · by_cases h3 : 0 < q
      · by_cases h4 : p + q + 2 < 2 * h
        · exact er_LRLL hh hp hq hu h1 h2 h3 h4
        · by_cases h5 : q < p
          · exact er_LRLRL hh hp hq hu h1 h2 h3 h4 h5
          · exact er_LRLRR hh hp hq hu h1 h2 h3 h4 h5
      · by_cases h4 : p + 2 < 2 * h
        · exact er_LRRL hh hp hq hu h1 h2 h3 h4
        · exact er_LRRR hh hp hq hu h1 h2 h3 h4
  · by_cases h2 : p < q
    · by_cases h3 : q + 1 < 2 * h
      · exact er_RLL hh hp hq hu h1 h2 h3
      · exact er_RLR hh hp hq hu h1 h2 h3
    · by_cases h3 : p + 1 < 2 * h
      · by_cases h4 : q < p
        · exact er_RRLL hh hp hq hu h1 h2 h3 h4
        · by_cases h5 : h < q
          · exact er_RRLRL hh hp hq hu h1 h2 h3 h4 h5
          · exact er_RRLRR hh hp hq hu h1 h2 h3 h4 h5
      · by_cases h4 : q < p
        · exact er_RRRL hh hp hq hu h1 h2 h3 h4
        · exact er_RRRR hh hp hq hu h1 h2 h3 h4

/- Odd-modulus paths, including the two modifications of the marking rule. -/

section
variable {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : g (2 * h + 1) p q = 1)
include hh hp hq hu

lemma or_LLLLL
    (h1 : 2 * h < p + q)
    (h2 : q < p)
    (h3 : p < 2 * h)
    (h4 : h + 1 < p)
    (h5 : q < h)
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (q) (2 * h - (p)) ?_
  refine runO 1 0 1 (2 * h - (p)) ?_
  exact endO

lemma or_LLLLRL
    (h1 : 2 * h < p + q)
    (h2 : q < p)
    (h3 : p < 2 * h)
    (h4 : h + 1 < p)
    (h5 : ¬ (q < h))
    (h6 : h < q)
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (q) (2 * h - (p)) ?_
  refine runO 1 0 1 (2 * h - (p)) ?_
  exact endO

lemma or_LLLLRRL
    (_h1 : 2 * h < p + q)
    (_h2 : q < p)
    (_h3 : p < 2 * h)
    (h4 : h + 1 < p)
    (h5 : ¬ (q < h))
    (h6 : ¬ (h < q))
    (h7 : p + 1 < h + q)
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (q) (2 * q - (p + 1)) ?_
  refine runO 1 0 1 (2 * q - (p + 1)) ?_
  refine runO 1 0 0 (1) ?_
  exact endO

lemma or_LLLLRRR
    (_h1 : 2 * h < p + q)
    (_h2 : q < p)
    (h3 : p < 2 * h)
    (_h4 : h + 1 < p)
    (h5 : ¬ (q < h))
    (h6 : ¬ (h < q))
    (h7 : ¬ (p + 1 < h + q))
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (q) (0) ?_
  refine runO 1 0 0 (1) ?_
  exact endO

lemma or_LLLR
    (h1 : 2 * h < p + q)
    (h2 : q < p)
    (h3 : p < 2 * h)
    (h4 : ¬ (h + 1 < p))
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (q) (q - (2)) ?_
  refine runO 1 0 1 (q - (2)) ?_
  refine runO 1 0 0 (1) ?_
  exact endO

lemma or_LLR
    (_h1 : 2 * h < p + q)
    (h2 : q < p)
    (h3 : ¬ (p < 2 * h))
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (q) (0) ?_
  exact endO

lemma or_LRLLL
    (h1 : 2 * h < p + q)
    (_h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : h < p)
    (h5 : q < 2 * h)
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (q) (2 * h + 1 - (p)) ?_
  refine runO 1 0 1 (2 * h - (q)) ?_
  refine runO 0 0 1 (1) ?_
  refine runO 1 0 1 (q - (p)) ?_
  exact endO

lemma or_LRLLRL
    (h1 : 2 * h < p + q)
    (_h2 : ¬ (q < p))
    (h3 : p < q)
    (_h4 : h < p)
    (h5 : ¬ (q < 2 * h))
    (h6 : h + 1 < p)
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (q) (q + 1 - (p)) ?_
  refine runO 0 0 1 (1) ?_
  refine runO 1 0 1 (q - (p)) ?_
  exact endO

lemma or_LRLLRR
    (_h1 : 2 * h < p + q)
    (_h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : h < p)
    (h5 : ¬ (q < 2 * h))
    (h6 : ¬ (h + 1 < p))
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (h) (q) ?_
  refine runO 0 0 1 (1) ?_
  refine runO 1 0 1 (h - (1)) ?_
  refine (rS ((o0).2 (by omega)) (by omega)).trans ?_
  exact endO

lemma or_LRLRLL
    (h1 : 2 * h < p + q)
    (_h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (h < p))
    (h5 : p + 1 < q)
    (h6 : q < h + p)
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (q + 1) (p + 1) ?_
  refine runO 1 0 1 (2 * p - (q)) ?_
  refine runO 0 0 1 (1) ?_
  refine runO 1 0 1 (q - (p + 1)) ?_
  refine runO3 1 1 1 (1) ?_
  exact endO

lemma or_LRLRLR
    (h1 : 2 * h < p + q)
    (_h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (h < p))
    (h5 : p + 1 < q)
    (h6 : ¬ (q < h + p))
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (0) (p) ?_
  refine (rS ((o0).2 (by omega)) (by omega)).trans ?_
  exact endO

lemma or_LRLRR
    (h1 : 2 * h < p + q)
    (_h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (h < p))
    (h5 : ¬ (p + 1 < q))
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (q + 1) (q) ?_
  refine runO 1 0 1 (p - (1)) ?_
  refine runO 0 0 1 (1) ?_
  refine runO3 1 1 1 (1) ?_
  exact endO

lemma or_LRRL
    (h1 : 2 * h < p + q)
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : q < 2 * h)
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (q) (2 * h + 1 - (q)) ?_
  refine runO 1 0 1 (2 * h - (q)) ?_
  refine runO 0 0 1 (1) ?_
  exact endO

lemma or_LRRR
    (h1 : 2 * h < p + q)
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : ¬ (q < 2 * h))
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (q) (1) ?_
  refine runO 0 0 1 (1) ?_
  exact endO

lemma or_RLLL
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : p + 2 < q)
    (h4 : q + 1 < h)
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (2 * h - (p)) (2 * h + 1 - (q)) ?_
  refine runO3 1 1 1 (h - (q + 1)) ?_
  refine runO 1 1 0 (q - (p)) ?_
  refine runO 1 0 1 (p + 2) ?_
  refine runO 0 0 1 (1) ?_
  refine runO 1 0 1 (q - (p + 2)) ?_
  refine runO3 1 1 1 (h + 1 - (q)) ?_
  exact endO

lemma or_RLLRL
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : p + 2 < q)
    (h4 : ¬ (q + 1 < h))
    (h5 : 0 < p)
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (2 * h + 1 - (p)) (h + 2) ?_
  refine runO 1 1 0 (q - (p)) ?_
  refine runO3 1 1 1 (1) ?_
  refine runO 1 0 1 (p) ?_
  refine runO 0 0 1 (1) ?_
  refine runO 1 0 1 (q - (p + 1)) ?_
  refine runO3 1 1 1 (2) ?_
  exact endO

lemma or_RLLRRL
    (_h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (_h3 : p + 2 < q)
    (h4 : ¬ (q + 1 < h))
    (h5 : ¬ (0 < p))
    (h6 : q < h)
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (h + 1) (2 * h) ?_
  refine runO 1 1 0 (q) ?_
  refine runO3 1 1 1 (1) ?_
  refine runO 0 0 1 (1) ?_
  refine runO 1 0 1 (q - (1)) ?_
  refine runO3 1 1 1 (1) ?_
  refine (rS ((o1).2 (by omega)) (by omega)).trans ?_
  exact endO

lemma or_RLLRRR
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : p + 2 < q)
    (_h4 : ¬ (q + 1 < h))
    (h5 : ¬ (0 < p))
    (h6 : ¬ (q < h))
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (q) (2 * q - (1)) ?_
  refine runO 1 1 0 (q - (1)) ?_
  refine runO3 1 1 1 (1) ?_
  refine runO 1 0 1 (q - (1)) ?_
  refine (rS ((o0).2 (by omega)) (by omega)).trans ?_
  exact endO

lemma or_RLRLLL
    (_h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : ¬ (p + 2 < q))
    (h4 : p < q)
    (h5 : p + 1 < q)
    (h6 : q + 1 < h)
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (2 * h - (p)) (2 * h + 1 - (q)) ?_
  refine runO3 1 1 1 (h - (q + 1)) ?_
  refine runO 1 1 0 (2) ?_
  refine runO 1 0 1 (q) ?_
  refine runO 0 0 1 (1) ?_
  refine runO3 1 1 1 (h + 1 - (q)) ?_
  exact endO

lemma or_RLRLLR
    (_h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : ¬ (p + 2 < q))
    (h4 : p < q)
    (h5 : p + 1 < q)
    (h6 : ¬ (q + 1 < h))
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (h + 4) (h + 2) ?_
  refine runO 1 1 0 (2) ?_
  refine runO3 1 1 1 (1) ?_
  refine runO 1 0 1 (p) ?_
  refine runO 0 0 1 (1) ?_
  refine runO 1 0 1 (1) ?_
  refine runO3 1 1 1 (2) ?_
  exact endO

lemma or_RLRLRL
    (_h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : ¬ (p + 2 < q))
    (h4 : p < q)
    (h5 : ¬ (p + 1 < q))
    (h6 : q + 1 < h)
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (2 * h - (q)) (2 * h - (q)) ?_
  refine runO3 1 1 1 (h - (q + 1)) ?_
  refine runO 1 1 0 (1) ?_
  refine runO 1 0 1 (q + 1) ?_
  refine runO3 1 1 1 (h - (q)) ?_
  exact endO

lemma or_RLRLRR
    (_h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (h3 : ¬ (p + 2 < q))
    (h4 : p < q)
    (h5 : ¬ (p + 1 < q))
    (h6 : ¬ (q + 1 < h))
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (h + 3) (h + 2) ?_
  refine runO 1 1 0 (1) ?_
  refine runO3 1 1 1 (1) ?_
  refine runO 1 0 1 (p) ?_
  refine runO 0 0 1 (1) ?_
  refine runO3 1 1 1 (2) ?_
  exact endO

lemma or_RLRRLL
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (_h3 : ¬ (p + 2 < q))
    (h4 : ¬ (p < q))
    (h5 : p + 1 < h)
    (h6 : 0 < q)
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (2 * h - (p + 1)) (2 * h - (q)) ?_
  refine runO3 1 1 1 (h - (p + 1)) ?_
  refine runO 1 0 1 (p + 1 - (q)) ?_
  refine runO 1 0 0 (1) ?_
  refine runO 1 0 1 (q) ?_
  refine runO 0 1 1 (p + 1 - (q)) ?_
  refine runO3 1 1 1 (h - (p + 1)) ?_
  exact endO

lemma or_RLRRLRL
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (_h3 : ¬ (p + 2 < q))
    (h4 : ¬ (p < q))
    (h5 : p + 1 < h)
    (h6 : ¬ (0 < q))
    (h7 : 0 < p)
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (2 * h - (p)) (2 * h) ?_
  refine runO3 1 1 1 (h - (p + 1)) ?_
  refine runO 1 0 1 (p + 1) ?_
  refine runO 0 1 0 (1) ?_
  refine runO 0 1 1 (p) ?_
  refine runO3 1 1 1 (h - (p)) ?_
  exact endO

lemma or_RLRRLRR
    (h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (_h3 : ¬ (p + 2 < q))
    (h4 : ¬ (p < q))
    (h5 : p + 1 < h)
    (h6 : ¬ (0 < q))
    (h7 : ¬ (0 < p))
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (2 * h) (2 * h) ?_
  refine runO3 1 1 1 (h - (1)) ?_
  refine runO 1 0 1 (1) ?_
  refine runO 0 1 1 (1) ?_
  refine runO3 1 1 1 (h - (1)) ?_
  refine (rS ((o1).2 (by omega)) (by omega)).trans ?_
  refine (rS ((o1).2 (by omega)) (by omega)).trans ?_
  exact endO

lemma or_RLRRRL
    (_h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (_h3 : ¬ (p + 2 < q))
    (h4 : ¬ (p < q))
    (h5 : ¬ (p + 1 < h))
    (h6 : q + 1 < p)
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (h) (2 * p - (q)) ?_
  refine runO3 1 1 1 (1) ?_
  refine runO 1 0 1 (p - (q + 1)) ?_
  refine runO 1 0 0 (1) ?_
  refine runO 1 0 1 (q + 1) ?_
  refine runO 0 1 1 (p - (q + 1)) ?_
  refine runO 0 1 0 (1) ?_
  exact endO

lemma or_RLRRRRL
    (_h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (_h3 : ¬ (p + 2 < q))
    (h4 : ¬ (p < q))
    (h5 : ¬ (p + 1 < h))
    (h6 : ¬ (q + 1 < p))
    (h7 : q < p)
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (h) (h) ?_
  refine runO3 1 1 1 (1) ?_
  refine runO 1 0 0 (1) ?_
  refine runO 1 0 1 (p) ?_
  refine runO 0 1 0 (1) ?_
  exact endO

lemma or_RLRRRRR
    (_h1 : ¬ (2 * h < p + q))
    (h2 : p < h)
    (_h3 : ¬ (p + 2 < q))
    (h4 : ¬ (p < q))
    (h5 : ¬ (p + 1 < h))
    (h6 : ¬ (q + 1 < p))
    (h7 : ¬ (q < p))
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (h + 1) (h + 1) ?_
  refine runO3 1 1 1 (1) ?_
  refine runO 1 0 1 (q) ?_
  refine runO3 1 1 1 (1) ?_
  exact endO

lemma or_RRLL
    (_h1 : ¬ (2 * h < p + q))
    (h2 : ¬ (p < h))
    (h3 : p + q + 1 < 2 * h)
    (h4 : 0 < q)
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (q) (2 * h - (p + 1)) ?_
  refine runO 1 0 1 (2 * h - (p + q + 1)) ?_
  refine runO 1 0 0 (1) ?_
  refine runO 1 0 1 (q) ?_
  exact endO

lemma or_RRLR
    (_h1 : ¬ (2 * h < p + q))
    (h2 : ¬ (p < h))
    (h3 : p + q + 1 < 2 * h)
    (h4 : ¬ (0 < q))
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (0) (2 * h - (p + 1)) ?_
  refine runO 1 0 1 (2 * h - (p + 1)) ?_
  refine runO 1 0 0 (1) ?_
  exact endO

lemma or_RRRLL
    (h1 : ¬ (2 * h < p + q))
    (h2 : ¬ (p < h))
    (h3 : ¬ (p + q + 1 < 2 * h))
    (h4 : 0 < q)
    (h5 : q < p)
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (q) (q) ?_
  refine runO 1 0 0 (1) ?_
  refine runO 1 0 1 (q) ?_
  exact endO

lemma or_RRRLR
    (h1 : ¬ (2 * h < p + q))
    (h2 : ¬ (p < h))
    (h3 : ¬ (p + q + 1 < 2 * h))
    (h4 : 0 < q)
    (h5 : ¬ (q < p))
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (q) (q - (1)) ?_
  refine runO 1 0 1 (q - (1)) ?_
  refine runO 1 0 0 (1) ?_
  exact endO

lemma or_RRRR
    (h1 : ¬ (2 * h < p + q))
    (h2 : ¬ (p < h))
    (h3 : ¬ (p + q + 1 < 2 * h))
    (h4 : ¬ (0 < q))
    : R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  have hu' := (o1 hp hq).mp hu
  refine goalO (0) (0) ?_
  refine runO 1 0 0 (1) ?_
  exact endO

end

lemma reach_oddReturn {h p q : ℕ} (hh : 4 ≤ h) (hp : p < 2 * h + 1)
    (hq : q < 2 * h + 1) (hu : g (2 * h + 1) p q = 1) :
    R (2 * h + 1) (p, q, 0) ((O h p q).1, (O h p q).2, 0) := by
  by_cases h1 : 2 * h < p + q
  · by_cases h2 : q < p
    · by_cases h3 : p < 2 * h
      · by_cases h4 : h + 1 < p
        · by_cases h5 : q < h
          · exact or_LLLLL hh hp hq hu h1 h2 h3 h4 h5
          · by_cases h6 : h < q
            · exact or_LLLLRL hh hp hq hu h1 h2 h3 h4 h5 h6
            · by_cases h7 : p + 1 < h + q
              · exact or_LLLLRRL hh hp hq hu h1 h2 h3 h4 h5 h6 h7
              · exact or_LLLLRRR hh hp hq hu h1 h2 h3 h4 h5 h6 h7
        · exact or_LLLR hh hp hq hu h1 h2 h3 h4
      · exact or_LLR hh hp hq hu h1 h2 h3
    · by_cases h3 : p < q
      · by_cases h4 : h < p
        · by_cases h5 : q < 2 * h
          · exact or_LRLLL hh hp hq hu h1 h2 h3 h4 h5
          · by_cases h6 : h + 1 < p
            · exact or_LRLLRL hh hp hq hu h1 h2 h3 h4 h5 h6
            · exact or_LRLLRR hh hp hq hu h1 h2 h3 h4 h5 h6
        · by_cases h5 : p + 1 < q
          · by_cases h6 : q < h + p
            · exact or_LRLRLL hh hp hq hu h1 h2 h3 h4 h5 h6
            · exact or_LRLRLR hh hp hq hu h1 h2 h3 h4 h5 h6
          · exact or_LRLRR hh hp hq hu h1 h2 h3 h4 h5
      · by_cases h4 : q < 2 * h
        · exact or_LRRL hh hp hq hu h1 h2 h3 h4
        · exact or_LRRR hh hp hq hu h1 h2 h3 h4
  · by_cases h2 : p < h
    · by_cases h3 : p + 2 < q
      · by_cases h4 : q + 1 < h
        · exact or_RLLL hh hp hq hu h1 h2 h3 h4
        · by_cases h5 : 0 < p
          · exact or_RLLRL hh hp hq hu h1 h2 h3 h4 h5
          · by_cases h6 : q < h
            · exact or_RLLRRL hh hp hq hu h1 h2 h3 h4 h5 h6
            · exact or_RLLRRR hh hp hq hu h1 h2 h3 h4 h5 h6
      · by_cases h4 : p < q
        · by_cases h5 : p + 1 < q
          · by_cases h6 : q + 1 < h
            · exact or_RLRLLL hh hp hq hu h1 h2 h3 h4 h5 h6
            · exact or_RLRLLR hh hp hq hu h1 h2 h3 h4 h5 h6
          · by_cases h6 : q + 1 < h
            · exact or_RLRLRL hh hp hq hu h1 h2 h3 h4 h5 h6
            · exact or_RLRLRR hh hp hq hu h1 h2 h3 h4 h5 h6
        · by_cases h5 : p + 1 < h
          · by_cases h6 : 0 < q
            · exact or_RLRRLL hh hp hq hu h1 h2 h3 h4 h5 h6
            · by_cases h7 : 0 < p
              · exact or_RLRRLRL hh hp hq hu h1 h2 h3 h4 h5 h6 h7
              · exact or_RLRRLRR hh hp hq hu h1 h2 h3 h4 h5 h6 h7
          · by_cases h6 : q + 1 < p
            · exact or_RLRRRL hh hp hq hu h1 h2 h3 h4 h5 h6
            · by_cases h7 : q < p
              · exact or_RLRRRRL hh hp hq hu h1 h2 h3 h4 h5 h6 h7
              · exact or_RLRRRRR hh hp hq hu h1 h2 h3 h4 h5 h6 h7
    · by_cases h3 : p + q + 1 < 2 * h
      · by_cases h4 : 0 < q
        · exact or_RRLL hh hp hq hu h1 h2 h3 h4
        · exact or_RRLR hh hp hq hu h1 h2 h3 h4
      · by_cases h4 : 0 < q
        · by_cases h5 : q < p
          · exact or_RRRLL hh hp hq hu h1 h2 h3 h4 h5
          · exact or_RRRLR hh hp hq hu h1 h2 h3 h4 h5
        · exact or_RRRR hh hp hq hu h1 h2 h3 h4

/- A post-drop pair is unmarked. The explicit maps preserve this condition. -/

def IS (m p q : ℕ) : Prop :=
  p < m ∧ q < m ∧ g m p q = 1

lemma ec {h p q : ℕ} (hh : 4 ≤ h) (hs : IS (2*h) p q) :
    IS (2*h) (E h p q).1 (E h p q).2 := by
  obtain ⟨hp,hq,hu⟩ := hs
  have hm := (ev1 hp hq).mp hu
  unfold E
  dsimp only
  split_ifs <;> dsimp only <;>
    exact ⟨by omega, by omega, (ev1).2 (by omega)⟩

lemma oc {h p q : ℕ} (hh : 4 ≤ h) (hs : IS (2*h+1) p q) :
    IS (2*h+1) (O h p q).1 (O h p q).2 := by
  obtain ⟨hp,hq,hu⟩ := hs
  have hm := (o1 hp hq).mp hu
  unfold O
  dsimp only
  split_ifs <;> dsimp only <;>
    exact ⟨by omega, by omega, (o1).2 (by omega)⟩

lemma eT {h p q r s : ℕ} (hh : 4 ≤ h) (hs : IS (2*h) p q)
    (eq : E h p q = (r,s)) : IS (2*h) r s ∧ R (2*h) (p,q,0) (r,s,0) := by
  have closed := ec hh hs
  have walk := reach_evenReturn hh hs.1 hs.2.1 hs.2.2
  rw [eq] at closed walk
  exact ⟨closed, walk⟩

lemma oT {h p q r s : ℕ} (hh : 4 ≤ h) (hs : IS (2*h+1) p q)
    (eq : O h p q = (r,s)) : IS (2*h+1) r s ∧ R (2*h+1) (p,q,0) (r,s,0) := by
  have closed := oc hh hs
  have walk := reach_oddReturn hh hs.1 hs.2.1 hs.2.2
  rw [eq] at closed walk
  exact ⟨closed, walk⟩

/- The maximum row and the midpoint row and column lead into the smaller square. -/

def TL (m h p q : ℕ) : Prop :=
  ∃ x y : ℕ, x < h ∧ y < h ∧ R m (p,q,0) (x,y,0)

lemma TL.prepend {m h p q r s : ℕ}
    (walk : R m (p,q,0) (r,s,0)) (tail : TL m h r s) : TL m h p q := by
  obtain ⟨x,y,hx,hy,path⟩ := tail
  exact ⟨x,y,hx,hy,walk.trans path⟩

lemma elC {h p q : ℕ} (hh : 4 ≤ h) (hs : IS (2*h) p q)
    (hql : q < h) : TL (2*h) h p q := by
  by_cases hpl : p < h
  · exact ⟨p,q,hpl,hql,R.refl _ _⟩
  have hp := hs.1
  have hq := hs.2.1
  have levels : (E h p q).1 < h ∧ (E h p q).2 < h := by
    unfold E
    dsimp only
    split_ifs <;> dsimp only <;> constructor <;> omega
  exact ⟨_,_,levels.1,levels.2,reach_evenReturn hh hs.1 hs.2.1 hs.2.2⟩

lemma efR {h q : ℕ} (hh : 4 ≤ h) (hs : IS (2*h) (2*h-1) q) :
    TL (2*h) h (2*h-1) q := by
  by_cases last : q = 2*h-1
  · have e : E h (2*h-1) q = (2*h-1,1) := by
      have hl : ¬ 2*h-1 < h := by omega
      simp [E, hl, last]
    obtain ⟨good,walk⟩ := eT hh hs e
    exact (elC hh good (by omega)).prepend walk
  · have e : E h (2*h-1) q = (q,0) := by
      have hl : ¬ 2*h-1 < h := by omega
      simp [E, hl, last]
    obtain ⟨good,walk⟩ := eT hh hs e
    exact (elC hh good (by omega)).prepend walk

lemma emC {h p : ℕ} (hh : 4 ≤ h) (hp : h < p)
    (hl : p < 2*h-1) (hs : IS (2*h) p h) : TL (2*h) h p h := by
  have e : E h p h = (h,2*h-1-p) := by
    have no1 : ¬ p < h := by omega
    have no2 : p ≠ 2*h-1 := by omega
    simp [E, no1, no2]
  obtain ⟨good,walk⟩ := eT hh hs e
  exact (elC hh good (by omega)).prepend walk

lemma reL {h p q : ℕ} (hh : 4 ≤ h) (hs : IS (2*h) p q) :
    TL (2*h) h p q := by
  by_cases lower : q < h
  · exact elC hh hs lower
  have high : h ≤ p := by
    have hm := (ev1 hs.1 hs.2.1).mp hs.2.2
    omega
  have hp := hs.1
  have hq := hs.2.1
  by_cases last : p = 2*h-1
  · subst p
    exact efR hh hs
  let r := E h p q
  have levels : r.1 = q ∧ r.2 ≤ h ∧ (r.2 = h → h < q) := by
    dsimp only [r, E]
    split_ifs <;> dsimp only <;> refine ⟨by omega,by omega,by omega⟩
  have good := ec hh hs
  have walk := reach_evenReturn hh hs.1 hs.2.1 hs.2.2
  change IS (2*h) r.1 r.2 at good
  change R (2*h) (p,q,0) (r.1,r.2,0) at walk
  apply TL.prepend walk
  by_cases qlast : q = 2*h-1
  · have eq : r.1 = 2*h-1 := levels.1.trans qlast
    rw [eq] at good ⊢
    exact efR hh good
  by_cases rs : r.2 < h
  · exact elC hh good rs
  have e : r.2 = h := by omega
  have lo := levels.2.2 e
  rw [levels.1,e] at good ⊢
  exact emC hh lo (by omega) good

lemma olC {h p q : ℕ} (hh : 4 ≤ h) (hs : IS (2*h+1) p q)
    (hql : q < h) : TL (2*h+1) h p q := by
  by_cases hpl : p < h
  · exact ⟨p,q,hpl,hql,R.refl _ _⟩
  have hp := hs.1
  have hq := hs.2.1
  have levels : (O h p q).1 < h ∧ (O h p q).2 < h := by
    unfold O
    dsimp only
    split_ifs <;> dsimp only <;> constructor <;> omega
  exact ⟨_,_,levels.1,levels.2,reach_oddReturn hh hs.1 hs.2.1 hs.2.2⟩

lemma ofR {h q : ℕ} (hh : 4 ≤ h) (hs : IS (2*h+1) (2*h) q) :
    TL (2*h+1) h (2*h) q := by
  by_cases last : q = 2*h
  · have e : O h (2*h) q = (2*h,1) := by
      have hl : ¬ 2*h < h := by omega
      simp [O, hl, last]
    obtain ⟨good,walk⟩ := oT hh hs e
    exact (olC hh good (by omega)).prepend walk
  · have e : O h (2*h) q = (q,0) := by
      have hl : ¬ 2*h < h := by omega
      simp [O, hl, last]
    obtain ⟨good,walk⟩ := oT hh hs e
    exact (olC hh good (by omega)).prepend walk

lemma omC {h p : ℕ} (hh : 4 ≤ h) (hp : h ≤ p)
    (hl : p < 2*h) (hs : IS (2*h+1) p h) : TL (2*h+1) h p h := by
  have e : O h p h = (h,2*h-p-1) := by
    have no1 : ¬ p < h := by omega
    have no2 : p ≠ 2*h := by omega
    simp [O, no1, no2]
  obtain ⟨good,walk⟩ := oT hh hs e
  exact (olC hh good (by omega)).prepend walk

lemma oEx {h : ℕ} (hh : 4 ≤ h) (hs : IS (2*h+1) 0 h) :
    TL (2*h+1) h 0 h := by
  have e : O h 0 h = (h,2*h-1) := by
    have hpos : 0 < h := by omega
    simp [O, hpos]
  obtain ⟨good,first⟩ := oT hh hs e
  have e' : O h h (2*h-1) = (2*h,h+1) := by
    unfold O
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega
  obtain ⟨good',second⟩ := oT hh good e'
  exact (ofR hh good').prepend (first.trans second)

lemma omK {h : ℕ} (hh : 4 ≤ h) (hs : IS (2*h+1) h (2*h)) :
    TL (2*h+1) h h (2*h) := by
  have e : O h h (2*h) = (0,h) := by
    unfold O
    dsimp only
    split_ifs <;> first | rfl | omega
  obtain ⟨good,walk⟩ := oT hh hs e
  exact (oEx hh good).prepend walk

lemma oaM {h p q : ℕ} (hh : 4 ≤ h) (hp : h < p) (hpl : p < 2*h)
    (hq : h < q) (hs : IS (2*h+1) p q) : TL (2*h+1) h p q := by
  by_cases exception : q=2*h ∧ p=h+1
  · obtain ⟨rfl,rfl⟩ := exception
    have e : O h (h+1) (2*h) = (h,2*h) := by
      unfold O
      dsimp only
      split_ifs <;> first | rfl | omega
    obtain ⟨good,walk⟩ := oT hh hs e
    exact (omK hh good).prepend walk
  have hqu := hs.2.1
  let r := O h p q
  have levels : r.1 = q ∧ r.2 ≤ h := by
    dsimp only [r, O]
    split_ifs <;> dsimp only <;> constructor <;> omega
  have good := oc hh hs
  have walk := reach_oddReturn hh hs.1 hs.2.1 hs.2.2
  change IS (2*h+1) r.1 r.2 at good
  change R (2*h+1) (p,q,0) (r.1,r.2,0) at walk
  apply TL.prepend walk
  by_cases qlast : q = 2*h
  · have eq : r.1 = 2*h := levels.1.trans qlast
    rw [eq] at good ⊢
    exact ofR hh good
  by_cases rs : r.2 < h
  · exact olC hh good rs
  have e : r.2 = h := by omega
  rw [levels.1,e] at good ⊢
  exact omC hh (by omega) (by omega) good

lemma omR {h q : ℕ} (hh : 4 ≤ h) (hq : h < q)
    (hs : IS (2*h+1) h q) : TL (2*h+1) h h q := by
  by_cases last : q = 2*h
  · subst q
    exact omK hh hs
  have hqu := hs.2.1
  have e : O h h q = (q+1,h+1) := by
    unfold O
    dsimp only
    split_ifs <;> first | rfl | omega
  obtain ⟨good,walk⟩ := oT hh hs e
  apply TL.prepend walk
  by_cases nextlast : q+1=2*h
  · rw [nextlast] at good ⊢
    exact ofR hh good
  · exact oaM hh (by omega) (by omega) (by omega) good

lemma roL {h p q : ℕ} (hh : 4 ≤ h) (hs : IS (2*h+1) p q) :
    TL (2*h+1) h p q := by
  by_cases lower : q < h
  · exact olC hh hs lower
  by_cases lowp : p < h
  · have hm := (o1 hs.1 hs.2.1).mp hs.2.2
    have ep : p=0 := by omega
    have eq : q=h := by omega
    subst p
    subst q
    exact oEx hh hs
  have hp := hs.1
  by_cases last : p=2*h
  · subst p
    exact ofR hh hs
  by_cases midq : q=h
  · subst q
    exact omC hh (by omega) (by omega) hs
  by_cases midp : p=h
  · subst p
    exact omR hh (by omega) hs
  · exact oaM hh (by omega) (by omega) (by omega) hs

/- Even return paths within the smaller square. -/


lemma eH {h p q : ℕ} {t : ℕ × ℕ × ℕ} (hh : 4 ≤ h) (hs : IS (2*h) p q) (r s : ℕ)
    (next : IS (2*h) r s → R (2*h) (r,s,0) t)
    (eq : E h p q = (r,s)) : R (2*h) (p,q,0) t := by
  obtain ⟨hs', walk⟩ := eT hh hs eq
  exact walk.trans (next hs')

lemma oH {h p q : ℕ} {t : ℕ × ℕ × ℕ} (hh : 4 ≤ h) (hs : IS (2*h+1) p q) (r s : ℕ)
    (next : IS (2*h+1) r s → R (2*h+1) (r,s,0) t)
    (eq : O h p q = (r,s)) : R (2*h+1) (p,q,0) t := by
  obtain ⟨hs', walk⟩ := oT hh hs eq
  exact walk.trans (next hs')

lemma reE {m p q : ℕ} (t : ℕ × ℕ) (eq : t = (p,q)) :
    R m (p,q,0) (t.1,t.2,0) := by rw [eq]; exact R.refl _ _

section
variable {h p q : ℕ} (hh : 4 ≤ h) (hs : IS (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
include hh hs hlp hlq

set_option maxHeartbeats 1100000 in
lemma reach_evenLowCaseLL
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    : R (2 * h) (p,q,0) ((L h p q).1, (L h p q).2,0) := by
  have hu := (ev1 hs.1 hs.2.1).mp hs.2.2
  refine eH hh hs (2 * h - (p + 1)) (2 * h - (q)) (λ s1 ↦ ?_) ?_
  refine eH hh s1 (2 * h - (q)) (p) (λ s2 ↦ ?_) ?_
  refine eH hh s2 (p) (q - (2)) (λ s3 ↦ ?_) ?_
  refine reE (L h p q) ?_
  all_goals
    first | unfold L | unfold E
    dsimp only
    split_ifs <;> simp only [pE, tA] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_evenLowCaseLR
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    : R (2 * h) (p,q,0) ((L h p q).1, (L h p q).2,0) := by
  have hu := (ev1 hs.1 hs.2.1).mp hs.2.2
  refine eH hh hs (2 * h - (1)) (2 * h - (q)) (λ s1 ↦ ?_) ?_
  refine eH hh s1 (2 * h - (q)) (0) (λ s2 ↦ ?_) ?_
  refine eH hh s2 (0) (q - (2)) (λ s3 ↦ ?_) ?_
  refine reE (L h p q) ?_
  all_goals
    first | unfold L | unfold E
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_evenLowCaseRLLL
    (_h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : p + 2 < h)
    (h4 : 0 < q)
    : R (2 * h) (p,q,0) ((L h p q).1, (L h p q).2,0) := by
  have hu := (ev1 hs.1 hs.2.1).mp hs.2.2
  refine eH hh hs (2 * h - (p + 2)) (2 * h - (q + 1)) (λ s1 ↦ ?_) ?_
  refine eH hh s1 (2 * h - (q + 1)) (p + 2) (λ s2 ↦ ?_) ?_
  refine eH hh s2 (p + 2) (q) (λ s3 ↦ ?_) ?_
  refine reE (L h p q) ?_
  all_goals
    first | unfold L | unfold E
    dsimp only
    split_ifs <;> simp only [pE, tA] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_evenLowCaseRLLR
    (_h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : p + 2 < h)
    (h4 : ¬ (0 < q))
    : R (2 * h) (p,q,0) ((L h p q).1, (L h p q).2,0) := by
  have hu := (ev1 hs.1 hs.2.1).mp hs.2.2
  refine eH hh hs (2 * h - (p + 2)) (2 * h - (1)) (λ s1 ↦ ?_) ?_
  refine eH hh s1 (2 * h - (1)) (p + 2) (λ s2 ↦ ?_) ?_
  refine eH hh s2 (p + 2) (0) (λ s3 ↦ ?_) ?_
  refine reE (L h p q) ?_
  all_goals
    first | unfold L | unfold E
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_evenLowCaseRLRLL
    (_h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : ¬ (p + 2 < h))
    (h4 : p + 1 < h)
    (h5 : 0 < q)
    : R (2 * h) (p,q,0) ((L h p q).1, (L h p q).2,0) := by
  have hu := (ev1 hs.1 hs.2.1).mp hs.2.2
  refine eH hh hs (h) (h + p + 1 - (q)) (λ s1 ↦ ?_) ?_
  refine eH hh s1 (h + p + 1 - (q)) (h) (λ s2 ↦ ?_) ?_
  refine eH hh s2 (h) (q) (λ s3 ↦ ?_) ?_
  refine eH hh s3 (q) (p) (λ s4 ↦ ?_) ?_
  refine reE (L h p q) ?_
  all_goals
    first | unfold L | unfold E
    dsimp only
    split_ifs <;> simp only [pE, tA] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_evenLowCaseRLRLR
    (_h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : ¬ (p + 2 < h))
    (h4 : p + 1 < h)
    (h5 : ¬ (0 < q))
    : R (2 * h) (p,q,0) ((L h p q).1, (L h p q).2,0) := by
  have hu := (ev1 hs.1 hs.2.1).mp hs.2.2
  refine eH hh hs (h) (h + p + 1) (λ s1 ↦ ?_) ?_
  refine eH hh s1 (h + p + 1) (h) (λ s2 ↦ ?_) ?_
  refine eH hh s2 (h) (0) (λ s3 ↦ ?_) ?_
  refine eH hh s3 (0) (p) (λ s4 ↦ ?_) ?_
  refine reE (L h p q) ?_
  all_goals
    first | unfold L | unfold E
    dsimp only
    split_ifs <;> simp only [pE, tA] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_evenLowCaseRLRR
    (_h1 : ¬ (p + 1 < q))
    (h2 : q < p)
    (h3 : ¬ (p + 2 < h))
    (h4 : ¬ (p + 1 < h))
    : R (2 * h) (p,q,0) ((L h p q).1, (L h p q).2,0) := by
  have hu := (ev1 hs.1 hs.2.1).mp hs.2.2
  refine eH hh hs (q) (p) (λ s1 ↦ ?_) ?_
  refine reE (L h p q) ?_
  all_goals
    first | unfold L | unfold E
    dsimp only
    split_ifs <;> simp only [pE, tA] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_evenLowCaseRRLL
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : p + q < h)
    : R (2 * h) (p,q,0) ((L h p q).1, (L h p q).2,0) := by
  have hu := (ev1 hs.1 hs.2.1).mp hs.2.2
  refine eH hh hs (2 * h - (q + 1)) (2 * h - (q + 1)) (λ s1 ↦ ?_) ?_
  refine eH hh s1 (2 * h - (q + 1)) (q + 1) (λ s2 ↦ ?_) ?_
  refine eH hh s2 (q + 1) (q) (λ s3 ↦ ?_) ?_
  refine reE (L h p q) ?_
  all_goals
    first | unfold L | unfold E
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_evenLowCaseRRLRL
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (p + q < h))
    (h5 : q + 3 < h)
    : R (2 * h) (p,q,0) ((L h p q).1, (L h p q).2,0) := by
  have hu := (ev1 hs.1 hs.2.1).mp hs.2.2
  refine eH hh hs (2 * h - (q + 1)) (2 * h - (q + 1)) (λ s1 ↦ ?_) ?_
  refine eH hh s1 (2 * h - (q + 1)) (q + 1) (λ s2 ↦ ?_) ?_
  refine eH hh s2 (q + 1) (q) (λ s3 ↦ ?_) ?_
  refine reE (L h p q) ?_
  all_goals
    first | unfold L | unfold E
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_evenLowCaseRRLRRL
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (h4 : ¬ (p + q < h))
    (h5 : ¬ (q + 3 < h))
    (h6 : q + 1 < h)
    : R (2 * h) (p,q,0) ((L h p q).1, (L h p q).2,0) := by
  have hu := (ev1 hs.1 hs.2.1).mp hs.2.2
  refine eH hh hs (2 * h - (q + 1)) (2 * h - (q + 1)) (λ s1 ↦ ?_) ?_
  refine eH hh s1 (2 * h - (q + 1)) (q + 1) (λ s2 ↦ ?_) ?_
  refine eH hh s2 (q + 1) (q) (λ s3 ↦ ?_) ?_
  refine reE (L h p q) ?_
  all_goals
    first | unfold L | unfold E
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_evenLowCaseRRLRRR
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : p < q)
    (_h4 : ¬ (p + q < h))
    (h5 : ¬ (q + 3 < h))
    (h6 : ¬ (q + 1 < h))
    : R (2 * h) (p,q,0) ((L h p q).1, (L h p q).2,0) := by
  have hu := (ev1 hs.1 hs.2.1).mp hs.2.2
  refine eH hh hs (h) (h) (λ s1 ↦ ?_) ?_
  refine eH hh s1 (h) (q) (λ s2 ↦ ?_) ?_
  refine eH hh s2 (q) (q) (λ s3 ↦ ?_) ?_
  refine reE (L h p q) ?_
  all_goals
    first | unfold L | unfold E
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_evenLowCaseRRRLL
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : 1 < q)
    (h5 : q + 1 < h)
    : R (2 * h) (p,q,0) ((L h p q).1, (L h p q).2,0) := by
  have hu := (ev1 hs.1 hs.2.1).mp hs.2.2
  refine eH hh hs (2 * h - (q + 1)) (2 * h - (q)) (λ s1 ↦ ?_) ?_
  refine eH hh s1 (2 * h - (q)) (q + 1) (λ s2 ↦ ?_) ?_
  refine eH hh s2 (q + 1) (q - (1)) (λ s3 ↦ ?_) ?_
  refine reE (L h p q) ?_
  all_goals
    first | unfold L | unfold E
    dsimp only
    split_ifs <;> simp only [pE, tA] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_evenLowCaseRRRLR
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (_h4 : 1 < q)
    (h5 : ¬ (q + 1 < h))
    : R (2 * h) (p,q,0) ((L h p q).1, (L h p q).2,0) := by
  have hu := (ev1 hs.1 hs.2.1).mp hs.2.2
  refine eH hh hs (h) (h + 1) (λ s1 ↦ ?_) ?_
  refine eH hh s1 (h + 1) (h) (λ s2 ↦ ?_) ?_
  refine eH hh s2 (h) (q - (1)) (λ s3 ↦ ?_) ?_
  refine eH hh s3 (q - (1)) (q - (1)) (λ s4 ↦ ?_) ?_
  refine reE (L h p q) ?_
  all_goals
    first | unfold L | unfold E
    dsimp only
    split_ifs <;> simp only [pE, tA] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_evenLowCaseRRRRL
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : ¬ (1 < q))
    (h5 : 0 < q)
    : R (2 * h) (p,q,0) ((L h p q).1, (L h p q).2,0) := by
  have hu := (ev1 hs.1 hs.2.1).mp hs.2.2
  refine eH hh hs (2 * h - (2)) (2 * h - (1)) (λ s1 ↦ ?_) ?_
  refine eH hh s1 (2 * h - (1)) (2) (λ s2 ↦ ?_) ?_
  refine eH hh s2 (2) (0) (λ s3 ↦ ?_) ?_
  refine reE (L h p q) ?_
  all_goals
    first | unfold L | unfold E
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_evenLowCaseRRRRR
    (h1 : ¬ (p + 1 < q))
    (h2 : ¬ (q < p))
    (h3 : ¬ (p < q))
    (h4 : ¬ (1 < q))
    (h5 : ¬ (0 < q))
    : R (2 * h) (p,q,0) ((L h p q).1, (L h p q).2,0) := by
  have hu := (ev1 hs.1 hs.2.1).mp hs.2.2
  refine eH hh hs (2 * h - (1)) (2 * h - (1)) (λ s1 ↦ ?_) ?_
  refine eH hh s1 (2 * h - (1)) (1) (λ s2 ↦ ?_) ?_
  refine eH hh s2 (1) (0) (λ s3 ↦ ?_) ?_
  refine reE (L h p q) ?_
  all_goals
    first | unfold L | unfold E
    dsimp only
    split_ifs <;> simp only [pE, tA] <;>
      omega

end

lemma reach_evenLow {h p q : ℕ} (hh : 4 ≤ h) (hs : IS (2 * h) p q)
    (hlp : p < h) (hlq : q < h)
    : R (2 * h) (p,q,0) ((L h p q).1, (L h p q).2,0) := by
  by_cases h1 : p + 1 < q
  · by_cases h2 : 0 < p
    · exact reach_evenLowCaseLL hh hs hlp hlq h1 h2
    · exact reach_evenLowCaseLR hh hs hlp hlq h1 h2
  · by_cases h2 : q < p
    · by_cases h3 : p + 2 < h
      · by_cases h4 : 0 < q
        · exact reach_evenLowCaseRLLL hh hs hlp hlq h1 h2 h3 h4
        · exact reach_evenLowCaseRLLR hh hs hlp hlq h1 h2 h3 h4
      · by_cases h4 : p + 1 < h
        · by_cases h5 : 0 < q
          · exact reach_evenLowCaseRLRLL hh hs hlp hlq h1 h2 h3 h4 h5
          · exact reach_evenLowCaseRLRLR hh hs hlp hlq h1 h2 h3 h4 h5
        · exact reach_evenLowCaseRLRR hh hs hlp hlq h1 h2 h3 h4
    · by_cases h3 : p < q
      · by_cases h4 : p + q < h
        · exact reach_evenLowCaseRRLL hh hs hlp hlq h1 h2 h3 h4
        · by_cases h5 : q + 3 < h
          · exact reach_evenLowCaseRRLRL hh hs hlp hlq h1 h2 h3 h4 h5
          · by_cases h6 : q + 1 < h
            · exact reach_evenLowCaseRRLRRL hh hs hlp hlq h1 h2 h3 h4 h5 h6
            · exact reach_evenLowCaseRRLRRR hh hs hlp hlq h1 h2 h3 h4 h5 h6
      · by_cases h4 : 1 < q
        · by_cases h5 : q + 1 < h
          · exact reach_evenLowCaseRRRLL hh hs hlp hlq h1 h2 h3 h4 h5
          · exact reach_evenLowCaseRRRLR hh hs hlp hlq h1 h2 h3 h4 h5
        · by_cases h5 : 0 < q
          · exact reach_evenLowCaseRRRRL hh hs hlp hlq h1 h2 h3 h4 h5
          · exact reach_evenLowCaseRRRRR hh hs hlp hlq h1 h2 h3 h4 h5

/- Odd return paths within the smaller square. -/


section
variable {h p q : ℕ} (hh : 4 ≤ h) (hs : IS (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
include hh hs hlp hlq

set_option maxHeartbeats 1100000 in
lemma reach_oddLowCaseLLL
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    (h3 : q + 1 < h)
    : R (2 * h + 1) (p,q,0) ((M h p q).1, (M h p q).2,0) := by
  have hu := (o1 hs.1 hs.2.1).mp hs.2.2
  refine oH hh hs (2 * h - (p)) (2 * h + 1 - (q)) (λ s1 ↦ ?_) ?_
  refine oH hh s1 (2 * h + 1 - (q)) (p) (λ s2 ↦ ?_) ?_
  refine oH hh s2 (p) (q - (2)) (λ s3 ↦ ?_) ?_
  refine reE (M h p q) ?_
  all_goals
    first | unfold M | unfold O
    dsimp only
    split_ifs <;> simp only [pE, tA] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_oddLowCaseLLRL
    (h1 : p + 1 < q)
    (_h2 : 0 < p)
    (h3 : ¬ (q + 1 < h))
    (h4 : 1 < p)
    : R (2 * h + 1) (p,q,0) ((M h p q).1, (M h p q).2,0) := by
  have hu := (o1 hs.1 hs.2.1).mp hs.2.2
  refine oH hh hs (2 * h + 1 - (p)) (h + 2) (λ s1 ↦ ?_) ?_
  refine oH hh s1 (h + 2) (p - (1)) (λ s2 ↦ ?_) ?_
  refine oH hh s2 (p - (1)) (q - (2)) (λ s3 ↦ ?_) ?_
  refine reE (M h p q) ?_
  all_goals
    first | unfold M | unfold O
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_oddLowCaseLLRR
    (h1 : p + 1 < q)
    (h2 : 0 < p)
    (h3 : ¬ (q + 1 < h))
    (h4 : ¬ (1 < p))
    : R (2 * h + 1) (p,q,0) ((M h p q).1, (M h p q).2,0) := by
  have hu := (o1 hs.1 hs.2.1).mp hs.2.2
  refine oH hh hs (2 * h) (h + 2) (λ s1 ↦ ?_) ?_
  refine oH hh s1 (h + 2) (0) (λ s2 ↦ ?_) ?_
  refine oH hh s2 (0) (q - (2)) (λ s3 ↦ ?_) ?_
  refine reE (M h p q) ?_
  all_goals
    first | unfold M | unfold O
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_oddLowCaseLRL
    (h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    (h3 : q + 1 < h)
    : R (2 * h + 1) (p,q,0) ((M h p q).1, (M h p q).2,0) := by
  have hu := (o1 hs.1 hs.2.1).mp hs.2.2
  refine oH hh hs (2 * h) (2 * h + 1 - (q)) (λ s1 ↦ ?_) ?_
  refine oH hh s1 (2 * h + 1 - (q)) (0) (λ s2 ↦ ?_) ?_
  refine oH hh s2 (0) (q - (2)) (λ s3 ↦ ?_) ?_
  refine reE (M h p q) ?_
  all_goals
    first | unfold M | unfold O
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_oddLowCaseLRR
    (_h1 : p + 1 < q)
    (h2 : ¬ (0 < p))
    (h3 : ¬ (q + 1 < h))
    : R (2 * h + 1) (p,q,0) ((M h p q).1, (M h p q).2,0) := by
  have hu := (o1 hs.1 hs.2.1).mp hs.2.2
  refine oH hh hs (h + 1) (2 * h) (λ s1 ↦ ?_) ?_
  refine oH hh s1 (h) (2 * h) (λ s2 ↦ ?_) ?_
  refine oH hh s2 (0) (h) (λ s3 ↦ ?_) ?_
  refine oH hh s3 (h) (h + q) (λ s4 ↦ ?_) ?_
  refine oH hh s4 (2 * h) (h + 1) (λ s5 ↦ ?_) ?_
  refine oH hh s5 (h + 1) (0) (λ s6 ↦ ?_) ?_
  refine oH hh s6 (0) (q - (1)) (λ s7 ↦ ?_) ?_
  refine reE (M h p q) ?_
  all_goals
    first | unfold M | unfold O
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_oddLowCaseRLL
    (h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : p < q)
    : R (2 * h + 1) (p,q,0) ((M h p q).1, (M h p q).2,0) := by
  have hu := (o1 hs.1 hs.2.1).mp hs.2.2
  refine oH hh hs (2 * h - (q)) (2 * h - (q)) (λ s1 ↦ ?_) ?_
  refine oH hh s1 (2 * h - (q)) (q + 1) (λ s2 ↦ ?_) ?_
  refine oH hh s2 (q + 1) (q) (λ s3 ↦ ?_) ?_
  refine reE (M h p q) ?_
  all_goals
    first | unfold M | unfold O
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_oddLowCaseRLRL
    (_h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : ¬ (p < q))
    (h4 : 0 < q)
    : R (2 * h + 1) (p,q,0) ((M h p q).1, (M h p q).2,0) := by
  have hu := (o1 hs.1 hs.2.1).mp hs.2.2
  refine oH hh hs (2 * h - (p + 1)) (2 * h - (q)) (λ s1 ↦ ?_) ?_
  refine oH hh s1 (2 * h - (q)) (p + 2) (λ s2 ↦ ?_) ?_
  refine oH hh s2 (p + 2) (q) (λ s3 ↦ ?_) ?_
  refine reE (M h p q) ?_
  all_goals
    first | unfold M | unfold O
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_oddLowCaseRLRRL
    (_h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : ¬ (p < q))
    (h4 : ¬ (0 < q))
    (h5 : 0 < p)
    : R (2 * h + 1) (p,q,0) ((M h p q).1, (M h p q).2,0) := by
  have hu := (o1 hs.1 hs.2.1).mp hs.2.2
  refine oH hh hs (2 * h - (p)) (2 * h) (λ s1 ↦ ?_) ?_
  refine oH hh s1 (2 * h) (p + 1) (λ s2 ↦ ?_) ?_
  refine oH hh s2 (p + 1) (0) (λ s3 ↦ ?_) ?_
  refine reE (M h p q) ?_
  all_goals
    first | unfold M | unfold O
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_oddLowCaseRLRRR
    (_h1 : ¬ (p + 1 < q))
    (h2 : p + 2 < h)
    (h3 : ¬ (p < q))
    (h4 : ¬ (0 < q))
    (h5 : ¬ (0 < p))
    : R (2 * h + 1) (p,q,0) ((M h p q).1, (M h p q).2,0) := by
  have hu := (o1 hs.1 hs.2.1).mp hs.2.2
  refine oH hh hs (2 * h) (2 * h) (λ s1 ↦ ?_) ?_
  refine oH hh s1 (2 * h) (1) (λ s2 ↦ ?_) ?_
  refine oH hh s2 (1) (0) (λ s3 ↦ ?_) ?_
  refine reE (M h p q) ?_
  all_goals
    first | unfold M | unfold O
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_oddLowCaseRRLLL
    (_h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (_h4 : 0 < q)
    (h5 : p < q)
    : R (2 * h + 1) (p,q,0) ((M h p q).1, (M h p q).2,0) := by
  have hu := (o1 hs.1 hs.2.1).mp hs.2.2
  refine oH hh hs (h + 3) (h + 2) (λ s1 ↦ ?_) ?_
  refine oH hh s1 (h + 2) (p - (1)) (λ s2 ↦ ?_) ?_
  refine oH hh s2 (p - (1)) (p - (1)) (λ s3 ↦ ?_) ?_
  refine reE (M h p q) ?_
  all_goals
    first | unfold M | unfold O
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_oddLowCaseRRLLR
    (_h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (h4 : 0 < q)
    (h5 : ¬ (p < q))
    : R (2 * h + 1) (p,q,0) ((M h p q).1, (M h p q).2,0) := by
  have hu := (o1 hs.1 hs.2.1).mp hs.2.2
  refine oH hh hs (h + 1) (2 * h - (q)) (λ s1 ↦ ?_) ?_
  refine oH hh s1 (2 * h - (q)) (h) (λ s2 ↦ ?_) ?_
  refine oH hh s2 (h) (q - (1)) (λ s3 ↦ ?_) ?_
  refine oH hh s3 (q - (1)) (p + 1) (λ s4 ↦ ?_) ?_
  refine reE (M h p q) ?_
  all_goals
    first | unfold M | unfold O
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_oddLowCaseRRLR
    (_h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : p + 1 < h)
    (h4 : ¬ (0 < q))
    : R (2 * h + 1) (p,q,0) ((M h p q).1, (M h p q).2,0) := by
  have hu := (o1 hs.1 hs.2.1).mp hs.2.2
  refine oH hh hs (h + 2) (2 * h) (λ s1 ↦ ?_) ?_
  refine oH hh s1 (2 * h) (p + 1) (λ s2 ↦ ?_) ?_
  refine oH hh s2 (p + 1) (0) (λ s3 ↦ ?_) ?_
  refine reE (M h p q) ?_
  all_goals
    first | unfold M | unfold O
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_oddLowCaseRRRL
    (_h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : q + 1 < p)
    : R (2 * h + 1) (p,q,0) ((M h p q).1, (M h p q).2,0) := by
  have hu := (o1 hs.1 hs.2.1).mp hs.2.2
  refine oH hh hs (h) (2 * p - (q)) (λ s1 ↦ ?_) ?_
  refine oH hh s1 (h + p - (q)) (h + 1) (λ s2 ↦ ?_) ?_
  refine oH hh s2 (h + 1) (q + 1) (λ s3 ↦ ?_) ?_
  refine oH hh s3 (q + 1) (p - (1)) (λ s4 ↦ ?_) ?_
  refine reE (M h p q) ?_
  all_goals
    first | unfold M | unfold O
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_oddLowCaseRRRRL
    (_h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : ¬ (q + 1 < p))
    (h5 : q < p)
    : R (2 * h + 1) (p,q,0) ((M h p q).1, (M h p q).2,0) := by
  have hu := (o1 hs.1 hs.2.1).mp hs.2.2
  refine oH hh hs (h) (h) (λ s1 ↦ ?_) ?_
  refine oH hh s1 (h) (p) (λ s2 ↦ ?_) ?_
  refine oH hh s2 (p) (p) (λ s3 ↦ ?_) ?_
  refine reE (M h p q) ?_
  all_goals
    first | unfold M | unfold O
    dsimp only
    split_ifs <;> simp only [pE, tA] <;>
      omega

set_option maxHeartbeats 1100000 in
lemma reach_oddLowCaseRRRRR
    (_h1 : ¬ (p + 1 < q))
    (h2 : ¬ (p + 2 < h))
    (h3 : ¬ (p + 1 < h))
    (h4 : ¬ (q + 1 < p))
    (h5 : ¬ (q < p))
    : R (2 * h + 1) (p,q,0) ((M h p q).1, (M h p q).2,0) := by
  have hu := (o1 hs.1 hs.2.1).mp hs.2.2
  refine oH hh hs (h + 1) (h + 1) (λ s1 ↦ ?_) ?_
  refine oH hh s1 (h + 1) (h) (λ s2 ↦ ?_) ?_
  refine oH hh s2 (h) (q - (1)) (λ s3 ↦ ?_) ?_
  refine oH hh s3 (q - (1)) (q) (λ s4 ↦ ?_) ?_
  refine reE (M h p q) ?_
  all_goals
    first | unfold M | unfold O
    dsimp only
    split_ifs <;> simp only [pE, tA, aT] <;>
      omega

end

lemma reach_oddLow {h p q : ℕ} (hh : 4 ≤ h) (hs : IS (2 * h + 1) p q)
    (hlp : p < h) (hlq : q < h)
    : R (2 * h + 1) (p,q,0) ((M h p q).1, (M h p q).2,0) := by
  by_cases h1 : p + 1 < q
  · by_cases h2 : 0 < p
    · by_cases h3 : q + 1 < h
      · exact reach_oddLowCaseLLL hh hs hlp hlq h1 h2 h3
      · by_cases h4 : 1 < p
        · exact reach_oddLowCaseLLRL hh hs hlp hlq h1 h2 h3 h4
        · exact reach_oddLowCaseLLRR hh hs hlp hlq h1 h2 h3 h4
    · by_cases h3 : q + 1 < h
      · exact reach_oddLowCaseLRL hh hs hlp hlq h1 h2 h3
      · exact reach_oddLowCaseLRR hh hs hlp hlq h1 h2 h3
  · by_cases h2 : p + 2 < h
    · by_cases h3 : p < q
      · exact reach_oddLowCaseRLL hh hs hlp hlq h1 h2 h3
      · by_cases h4 : 0 < q
        · exact reach_oddLowCaseRLRL hh hs hlp hlq h1 h2 h3 h4
        · by_cases h5 : 0 < p
          · exact reach_oddLowCaseRLRRL hh hs hlp hlq h1 h2 h3 h4 h5
          · exact reach_oddLowCaseRLRRR hh hs hlp hlq h1 h2 h3 h4 h5
    · by_cases h3 : p + 1 < h
      · by_cases h4 : 0 < q
        · by_cases h5 : p < q
          · exact reach_oddLowCaseRRLLL hh hs hlp hlq h1 h2 h3 h4 h5
          · exact reach_oddLowCaseRRLLR hh hs hlp hlq h1 h2 h3 h4 h5
        · exact reach_oddLowCaseRRLR hh hs hlp hlq h1 h2 h3 h4
      · by_cases h4 : q + 1 < p
        · exact reach_oddLowCaseRRRL hh hs hlp hlq h1 h2 h3 h4
        · by_cases h5 : q < p
          · exact reach_oddLowCaseRRRRL hh hs hlp hlq h1 h2 h3 h4 h5
          · exact reach_oddLowCaseRRRRR hh hs hlp hlq h1 h2 h3 h4 h5

/- In the even square, the two bottom rows connect each lower-triangular entry to its transpose. The diagonal and the next diagonal then connect every entry to zero. -/

lemma even_square_connected {h : ℕ} (hh : 4 ≤ h) (P : ℕ → ℕ → Prop)
    (zero : P 0 0)
    (edge : ∀ p q, p < h → q < h →
      (P p q ↔ P (L h p q).1 (L h p q).2)) :
    ∀ p q, p < h → q < h → P p q := by
  let n := h - 1
  have route {p q r s : ℕ} (hp : p ≤ n) (hq : q ≤ n)
      (he : L h p q = (r,s)) : P p q ↔ P r s := by
    simpa only [he] using edge p q (by omega) (by omega)
  have upper {p q : ℕ} (hpq : p + 2 ≤ q) (hq : q ≤ n) :
      P p q ↔ P p (q-2) := by
    apply route (by omega) hq
    unfold L
    dsimp only
    split_ifs <;> first | rfl | omega
  have swap {p q : ℕ} (hpq : q < p) (hp : p ≤ n) : P p q ↔ P q p := by
    suffices ∀ d p q, n - p = d → q < p → p ≤ n → (P p q ↔ P q p) from
      this (n-p) p q rfl hpq hp
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro p q hd hqp hp
      by_cases top : n ≤ p+1
      · apply route hp (by omega)
        unfold L
        dsimp only
        split_ifs <;> simp only [pE, tA] <;>
          omega
      · have firstStep : P p q ↔ P (p+2) q := by
          apply route hp (by omega)
          unfold L
          dsimp only
          split_ifs <;> first | rfl | omega
        have mid := ih (n-(p+2)) (by omega) (p+2) q rfl (by omega) (by omega)
        have last := upper (p := q) (q := p+2) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at last
        exact firstStep.trans (mid.trans last)
  have diag : ∀ i, i ≤ n → P i i := by
    intro i
    induction i with
    | zero => intro _; exact zero
    | succ i ih =>
      intro hi
      have known := ih (by omega)
      by_cases top : i+1 = n
      · have move : P (i+1) (i+1) ↔ P i i := by
          apply route hi hi
          unfold L
          dsimp only
          split_ifs <;> simp only [pE] <;>
            omega
        exact move.mpr known
      · have move : P (i+1) (i+1) ↔ P (i+2) i := by
          apply route hi hi
          have ne : i+1 ≠ h-1 := top
          simp [L, ne, Nat.add_assoc]
        have finish := upper (p:=i) (q:=i+2) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at finish
        exact move.mpr ((swap (by omega) (by omega)).mpr (finish.mpr known))
  have adjacent : ∀ i, i+1 ≤ n → P i (i+1) := by
    suffices ∀ d i, n-i=d → i+1 ≤ n → P i (i+1) from
      λ i hi ↦ this (n-i) i rfl hi
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hd hi
      by_cases top : i+1 = n
      · have move : P i (i+1) ↔ P n n := by
          apply route (by omega) hi
          unfold L
          dsimp only
          split_ifs <;> simp only [pE] <;>
            omega
        exact move.mpr (diag n le_rfl)
      · have move : P i (i+1) ↔ P (i+2) (i+1) := by
          apply route (by omega) hi
          unfold L
          dsimp only
          split_ifs <;> first | rfl | omega
        have next := ih (n-(i+1)) (by omega) (i+1) rfl (by omega)
        exact move.mpr ((swap (by omega) (by omega)).mpr next)
  have upperAll {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ n) : P p q := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      by_cases same : q=p
      · subst q
        exact diag p hq
      by_cases near : q=p+1
      · subst q
        exact adjacent p hq
      exact (upper (by omega) hq).mpr (ih (q-2) (by omega) (by omega) (by omega))
  intro p q hp hq
  by_cases sense : p ≤ q
  · exact upperAll sense (by omega)
  · exact (swap (by omega) (by omega)).mpr (upperAll (by omega) (by omega))

/- In the odd square, row and column moves preserve the parity of the moving coordinate. The boundary joins the resulting paths along the two diagonals. -/

lemma parity_interval (P : ℕ → Prop) (low high : ℕ)
    (step : ∀ i, low ≤ i → i+2 ≤ high → (P i ↔ P (i+2))) :
    ∀ a b, low ≤ a → a ≤ b → b ≤ high → a % 2 = b % 2 → (P a ↔ P b) := by
  intro a b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro ha hab hb he
    by_cases same : a=b
    · subst b
      rfl
    · have move := ih (b-2) (by omega) ha (by omega) (by omega) (by omega)
      have last := step (b-2) (by omega) (by omega)
      have eq : b-2+2=b := by omega
      rw [eq] at last
      exact move.trans last

lemma odd_square_connected {h : ℕ} (hh : 4 ≤ h) (P : ℕ → ℕ → Prop)
    (zero : P 0 0)
    (edge : ∀ p q, p < h → q < h →
      (P p q ↔ P (M h p q).1 (M h p q).2)) :
    ∀ p q, p < h → q < h → P p q := by
  let n := h-1
  let D := λ i ↦ P i i
  let U := λ i ↦ P i (i+1)
  have route {p q r s : ℕ} (hp : p ≤ n) (hq : q ≤ n)
      (he : M h p q = (r,s)) : P p q ↔ P r s := by
    simpa only [he] using edge p q (by omega) (by omega)
  have row {p a b : ℕ} (ha : p ≤ a) (hab : a ≤ b) (hb : b < n)
      (par : a % 2 = b % 2) : P p a ↔ P p b := by
    apply parity_interval (P p) p (n-1) _ a b ha hab (by omega) par
    intro i hi hib
    have go : P p (i+2) ↔ P p i := by
      apply route (by omega) (by omega)
      change i+2 ≤ h-1-1 at hib
      have h1 : p ≠ h-1 := by omega
      have h2 : i+2 ≠ 0 := by omega
      have h3 : p ≠ h-1-1 := by omega
      have h4 : i+2 ≠ h-1 := by omega
      have h5 : ¬ i+2 ≤ p+1 := by omega
      simp only [M, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5,
        Nat.add_sub_cancel]
    exact go.symm
  have col {q a b : ℕ} (ha : q ≤ a+1) (hab : a ≤ b) (hb : b ≤ n)
      (h0 : 0 < q) (hq : q < n) (par : a % 2 = b % 2) : P a q ↔ P b q := by
    apply parity_interval (λ i ↦ P i q) (q-1) n _ a b (by omega) hab hb par
    intro i hi hib
    apply route (by omega) (by omega)
    unfold M
    dsimp only
    split_ifs <;> first | rfl | omega
  have lastRow {q : ℕ} (hq : q+1 < n) : P n q ↔ P (q+1) (n-1) := by
    apply route le_rfl (by omega)
    unfold M
    dsimp only
    split_ifs <;> first | rfl | omega
  have penultimateRow {q : ℕ} (hq : q < n) (h0 : 0 < q) : P (n-1) q ↔ P (q-1) n := by
    apply route (by omega) (by omega)
    unfold M
    dsimp only
    split_ifs <;> first | rfl | omega
  have lastCol {p : ℕ} (hp : p+1 < n) (h0 : 0 < p) : P p n ↔ P (p-1) (n-2) := by
    apply route (by omega) le_rfl
    unfold M
    dsimp only
    split_ifs <;> first | rfl | omega
  have rowZeroEnd : P 0 n ↔ P 0 (n-1) := by
    apply route (by omega) le_rfl
    unfold M
    dsimp only
    split_ifs <;> first | rfl | omega
  have colZero : ∀ a, a ≤ n → P a 0 := by
    intro a
    induction a with
    | zero => intro _; exact zero
    | succ a ih =>
      intro ha
      have move : P a 0 ↔ P (a+1) 0 := by
        apply route (by omega) (by omega)
        unfold M
        dsimp only
        split_ifs <;> first | rfl | omega
      exact move.mp (ih (by omega))
  have corner : P (n-1) n ↔ D (n-2) := by
    apply route (by omega) le_rfl
    unfold M
    dsimp only
    split_ifs <;> first | rfl | omega
  have cornerNext : D n ↔ P (n-1) n := by
    apply route le_rfl le_rfl
    unfold M
    dsimp only
    split_ifs <;> first | rfl | omega
  have edgeToCorner : P n (n-1) ↔ D n := by
    apply route le_rfl (by omega)
    unfold M
    dsimp only
    split_ifs <;> first | rfl | omega
  have dNext {i : ℕ} (hi : 0 < i) (hb : i+2 ≤ n) (par : i % 2 = n % 2) :
      D i ↔ D (i+1) := by
    exact (col (q:=i) (a:=i) (b:=n) (by omega) (by omega) le_rfl hi (by omega) par).trans
      ((lastRow (by omega)).trans ((row (p:=i+1) (a:=i+1) (b:=n-1) le_rfl
        (by omega) (by omega) (by omega)).symm))
  have dToU {i : ℕ} (hi : 2 ≤ i) (hb : i < n) (par : i % 2 ≠ n % 2) :
      D i ↔ U (i-2) := by
    have tail := row (p:=i-2) (a:=i-2+1) (b:=n-2)
      (by omega) (by omega) (by omega) (by omega)
    have e : i-1-1=i-2 := by omega
    exact (col (q:=i) (a:=i) (b:=n-1) (by omega) (by omega) (by omega)
      (by omega) hb (by omega)).trans
      ((penultimateRow hb (by omega)).trans ((lastCol (p:=i-1) (by omega) (by omega)).trans
        (by simpa only [e] using tail.symm)))
  have uToD {i : ℕ} (hi : 0 < i) (hb : i+2 ≤ n) (par : i % 2 ≠ n % 2) :
      U i ↔ D (i-1) := by
    have middle := penultimateRow (q:=i+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at middle
    exact (col (q:=i+1) (a:=i) (b:=n-1) le_rfl (by omega) (by omega) (by omega)
      (by omega) (by omega)).trans
      (middle.trans ((lastCol (p:=i) (by omega) hi).trans
        ((row (p:=i-1) (a:=i-1) (b:=n-2) le_rfl (by omega) (by omega) (by omega)).symm)))
  have uNext {i : ℕ} (hb : i+3 ≤ n) (par : i % 2 = n % 2) :
      U i ↔ U (i+2) := by
    exact (col (q:=i+1) (a:=i) (b:=n) le_rfl (by omega) le_rfl (by omega)
      (by omega) par).trans
      ((lastRow (q:=i+1) (by omega)).trans
        ((row (p:=i+2) (a:=i+2+1) (b:=n-1) (by omega) (by omega) (by omega) (by omega)).symm))
  have uZeroOdd (par : n % 2 = 1) : U 0 := by
    have path := col (q:=1) (a:=0) (b:=n-1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have tail := row (p:=0) (a:=0) (b:=n-1) le_rfl (by omega) (by omega) (by omega)
    exact (path.trans ((penultimateRow (q:=1) (by omega) (by omega)).trans
      (rowZeroEnd.trans tail.symm))).mpr zero
  have diagOne : D 1 := by
    by_cases par : n % 2 = 0
    · have tail := row (p:=1) (a:=1) (b:=n-1) le_rfl (by omega) (by omega) (by omega)
      exact tail.mpr ((lastRow (q:=0) (by omega)).mp (colZero n le_rfl))
    · have move := dNext (i:=1) (by omega) (by omega) (by omega)
      have next := dToU (i:=2) (by omega) (by omega) (by omega)
      exact (move.trans next).mpr (uZeroOdd (by omega))
  have alignedDiag : ∀ i, i ≤ n → i % 2 = n % 2 → D i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi par
      by_cases base : i=0 ∨ i=1
      · rcases base with rfl | rfl
        · exact zero
        · exact diagOne
      have prev : D (i-2) := ih (i-2) (by omega) (by omega) (by omega)
      by_cases top : i=n
      · subst i
        exact (cornerNext.trans corner).mpr prev
      · have mid := dToU (i:=i+1) (by omega) (by omega) (by omega)
        have e : i+1-2=i-1 := by omega
        rw [e] at mid
        have last := uToD (i:=i-1) (by omega) (by omega) (by omega)
        have e' : i-1-1=i-2 := by omega
        change U (i-1) ↔ D (i-1-1) at last
        rw [e'] at last
        exact ((dNext (by omega) (by omega) par).trans (mid.trans last)).mpr prev
  have diag : ∀ i, i ≤ n → D i := by
    intro i hi
    by_cases par : i % 2 = n % 2
    · exact alignedDiag i hi par
    by_cases base : i=0 ∨ i=1 ∨ i=2
    · rcases base with rfl | rfl | rfl
      · exact zero
      · exact diagOne
      · exact (dToU (i:=2) (by omega) (by omega) par).mpr (uZeroOdd (by omega))
    have next := dToU (i:=i) (by omega) (by omega) par
    have last := uToD (i:=i-2) (by omega) (by omega) (by omega)
    exact (next.trans last).mpr (alignedDiag (i-2-1) (by omega) (by omega))
  have alignedU : ∀ d i, n-i=d → i+1 ≤ n → i % 2 = n % 2 → U i := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hd hi par
      by_cases top : i+2=n
      · have last := col (q:=i+1) (a:=i) (b:=n) le_rfl (by omega) le_rfl
          (by omega) (by omega) par
        have e : i+1=n-1 := by omega
        rw [e] at last
        have known := (last.trans edgeToCorner).mpr (diag n le_rfl)
        simpa only [U, e] using known
      · exact (uNext (by omega) par).mpr (ih (n-(i+2)) (by omega) (i+2) rfl (by omega) (by omega))
  have adjacent : ∀ i, i+1 ≤ n → U i := by
    intro i hi
    by_cases par : i % 2 = n % 2
    · exact alignedU (n-i) i rfl hi par
    by_cases top : i+1=n
    · have e : i=n-1 := by omega
      change P i (i+1)
      rw [top, e]
      exact corner.mpr (diag (n-2) (by omega))
    by_cases base : i=0
    · subst i
      exact uZeroOdd (by omega)
    · exact (uToD (by omega) (by omega) par).mpr (diag (i-1) (by omega))
  have upper {p q : ℕ} (hpq : p ≤ q) (hq : q < n) : P p q := by
    by_cases par : p % 2 = q % 2
    · exact (row (p:=p) (a:=p) (b:=q) le_rfl hpq hq par).mp (diag p (by omega))
    · exact (row (p:=p) (a:=p+1) (b:=q) (by omega) (by omega) hq (by omega)).mp
        (adjacent p (by omega))
  intro p q hp hq
  by_cases top : q=n
  · subst q
    by_cases corner1 : p=n
    · subst p
      exact diag n le_rfl
    by_cases corner2 : p=n-1
    · subst p
      exact corner.mpr (diag (n-2) (by omega))
    by_cases base : p=0
    · subst p
      exact rowZeroEnd.mpr (upper (by omega) (by omega))
    · exact (lastCol (by omega) (by omega)).mpr (upper (by omega) (by omega))
  by_cases lower : q ≤ p
  · by_cases base : q=0
    · subst q
      exact colZero p (by omega)
    by_cases par : q % 2 = p % 2
    · exact (col (q:=q) (a:=q) (b:=p) (by omega) lower (by omega) (by omega)
        (by omega) par).mp (diag q (by omega))
    · have e : q-1+1=q := by omega
      have known := adjacent (q-1) (by omega)
      change P (q-1) (q-1+1) at known
      rw [e] at known
      exact (col (q:=q) (a:=q-1) (b:=p) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).mp known
  · exact upper (by omega) (by omega)

/- It suffices to rule out a return at the period candidate divided by each of its prime divisors. -/

lemma full_of_period_eq_card {α : Type*} [Fintype α] {f : α → α} {z : α}
    (full : Function.minimalPeriod f z = Fintype.card α) :
    ∀ x : α, ∃ k : ℕ, f^[k] z = x := by
  let orbit := λ i : Fin (Fintype.card α) => f^[i.val] z
  have unique : Function.Injective orbit := by
    intro i j eq
    apply Fin.ext
    have hi : i.val < Function.minimalPeriod f z := by rw [full]; exact i.isLt
    have hj : j.val < Function.minimalPeriod f z := by rw [full]; exact j.isLt
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp eq
  have onto : Function.Surjective orbit := by
    by_contra h
    have lt := Fintype.card_lt_of_injective_not_surjective orbit unique h
    rw [Fintype.card_fin] at lt
    exact (lt_irrefl _ lt)
  intro x
  obtain ⟨i, hi⟩ := onto x
  exact ⟨i.val, hi⟩

lemma full_of_prime_checks {m : ℕ} [NeZero m]
    (finish : (F m)^[m^3] (0,0,0) = (0,0,0))
    (tests : ∀ p : ℕ, Nat.Prime p → p ∣ m → (F m)^[m^3/p] (0,0,0) ≠ (0,0,0)) :
    ∀ x : ZMod m × ZMod m × ZMod m, ∃ k : ℕ, (step m)^[k] (0,0,0) = x := by
  let origin : ℕ × ℕ × ℕ := (0,0,0)
  let z := cs m origin
  have hpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hs : Bd m origin := ⟨hpos,hpos,hpos⟩
  have periodic : Function.IsPeriodicPt (step m) (m^3) z := by
    change (step m)^[m^3] z = z
    rw [← ci hs, finish]
  let d := Function.minimalPeriod (step m) z
  have divides : d ∣ m^3 := periodic.minimalPeriod_dvd
  have full : d = m^3 := by
    by_contra ne
    obtain ⟨k, hk⟩ := divides
    have kon : k ≠ 1 := by
      intro eq
      apply ne
      simpa [eq] using hk.symm
    let p := k.minFac
    have prime : Nat.Prime p := Nat.minFac_prime kon
    have pk : p ∣ k := Nat.minFac_dvd k
    have pd : d*p ∣ m^3 := hk ▸ Nat.mul_dvd_mul_left d pk
    have pm3 : p ∣ m^3 := (dvd_mul_left p d).trans pd
    have pm : p ∣ m := prime.dvd_of_dvd_pow pm3
    have testDiv : d ∣ m^3/p := (Nat.dvd_div_iff_mul_dvd pm3).2
      (by simpa only [Nat.mul_comm p d] using pd)
    have htest := Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr testDiv
    have ztest : cs m ((F m)^[m^3/p] origin) = z :=
      (ci hs _).trans htest
    have et := congrArg br ztest
    rw [bc (fiB hs _), bc hs] at et
    exact tests p prime pm et
  have hf : Function.minimalPeriod (step m) z = Fintype.card (ZMod m × ZMod m × ZMod m) := by
    calc
      _ = m^3 := full
      _ = _ := by simp only [Fintype.card_prod, ZMod.card]; ring
  simpa only [z, origin, cs, Nat.cast_zero] using full_of_period_eq_card hf

/- Explicit short iterate calculations for moduli below eight. -/

lemma advance_1_1 : (F 1)^[1] (0, 0, 0) = (0, 0, 0) := by
  rfl

lemma advance_2_8 : (F 2)^[8] (0, 0, 0) = (0, 0, 0) := by
  rfl

lemma advance_3_27 : (F 3)^[27] (0, 0, 0) = (0, 0, 0) := by
  have e1 : (F 3)^[16] (0, 0, 0) = (0, 1, 2) := rfl
  have e2 : (F 3)^[11] (0, 1, 2) = (0, 0, 0) := rfl
  rw [show 27 = 11 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2]

lemma advance_4_64 : (F 4)^[64] (0, 0, 0) = (0, 0, 0) := by
  have e1 : (F 4)^[16] (0, 0, 0) = (3, 1, 0) := rfl
  have e2 : (F 4)^[16] (3, 1, 0) = (1, 3, 2) := rfl
  have e3 : (F 4)^[16] (1, 3, 2) = (3, 1, 2) := rfl
  have e4 : (F 4)^[16] (3, 1, 2) = (0, 0, 0) := rfl
  rw [show 64 = 16 + 16 + 16 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2, e3, e4]

lemma advance_5_125 : (F 5)^[125] (0, 0, 0) = (0, 0, 0) := by
  have e1 : (F 5)^[16] (0, 0, 0) = (4, 0, 4) := rfl
  have e2 : (F 5)^[16] (4, 0, 4) = (4, 2, 2) := rfl
  have e3 : (F 5)^[16] (4, 2, 2) = (1, 0, 2) := rfl
  have e4 : (F 5)^[16] (1, 0, 2) = (3, 2, 0) := rfl
  have e5 : (F 5)^[16] (3, 2, 0) = (0, 2, 3) := rfl
  have e6 : (F 5)^[16] (0, 2, 3) = (4, 2, 4) := rfl
  have e7 : (F 5)^[16] (4, 2, 4) = (0, 3, 3) := rfl
  have e8 : (F 5)^[13] (0, 3, 3) = (0, 0, 0) := rfl
  rw [show 125 = 13 + 16 + 16 + 16 + 16 + 16 + 16 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2, e3, e4, e5, e6, e7, e8]

lemma advance_6_216 : (F 6)^[216] (0, 0, 0) = (0, 0, 0) := by
  have e1 : (F 6)^[16] (0, 0, 0) = (4, 5, 5) := rfl
  have e2 : (F 6)^[16] (4, 5, 5) = (4, 1, 2) := rfl
  have e3 : (F 6)^[16] (4, 1, 2) = (4, 5, 2) := rfl
  have e4 : (F 6)^[16] (4, 5, 2) = (2, 1, 2) := rfl
  have e5 : (F 6)^[16] (2, 1, 2) = (4, 1, 5) := rfl
  have e6 : (F 6)^[16] (4, 1, 5) = (5, 1, 2) := rfl
  have e7 : (F 6)^[16] (5, 1, 2) = (0, 4, 3) := rfl
  have e8 : (F 6)^[16] (0, 4, 3) = (2, 1, 4) := rfl
  have e9 : (F 6)^[16] (2, 1, 4) = (4, 2, 5) := rfl
  have e10 : (F 6)^[16] (4, 2, 5) = (0, 2, 2) := rfl
  have e11 : (F 6)^[16] (0, 2, 2) = (0, 4, 5) := rfl
  have e12 : (F 6)^[16] (0, 4, 5) = (0, 2, 0) := rfl
  have e13 : (F 6)^[16] (0, 2, 0) = (4, 3, 5) := rfl
  have e14 : (F 6)^[8] (4, 3, 5) = (0, 0, 0) := rfl
  rw [show 216 = 8 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]

lemma advance_7_343 : (F 7)^[343] (0, 0, 0) = (0, 0, 0) := by
  have e1 : (F 7)^[16] (0, 0, 0) = (4, 5, 5) := rfl
  have e2 : (F 7)^[16] (4, 5, 5) = (3, 1, 2) := rfl
  have e3 : (F 7)^[16] (3, 1, 2) = (5, 6, 0) := rfl
  have e4 : (F 7)^[16] (5, 6, 0) = (2, 5, 1) := rfl
  have e5 : (F 7)^[16] (2, 5, 1) = (1, 5, 4) := rfl
  have e6 : (F 7)^[16] (1, 5, 4) = (1, 0, 6) := rfl
  have e7 : (F 7)^[16] (1, 0, 6) = (2, 3, 5) := rfl
  have e8 : (F 7)^[16] (2, 3, 5) = (5, 3, 0) := rfl
  have e9 : (F 7)^[16] (5, 3, 0) = (0, 1, 3) := rfl
  have e10 : (F 7)^[16] (0, 1, 3) = (5, 6, 4) := rfl
  have e11 : (F 7)^[16] (5, 6, 4) = (3, 0, 1) := rfl
  have e12 : (F 7)^[16] (3, 0, 1) = (3, 5, 0) := rfl
  have e13 : (F 7)^[16] (3, 5, 0) = (0, 5, 0) := rfl
  have e14 : (F 7)^[16] (0, 5, 0) = (2, 4, 3) := rfl
  have e15 : (F 7)^[16] (2, 4, 3) = (2, 0, 6) := rfl
  have e16 : (F 7)^[16] (2, 0, 6) = (2, 3, 6) := rfl
  have e17 : (F 7)^[16] (2, 3, 6) = (4, 2, 0) := rfl
  have e18 : (F 7)^[16] (4, 2, 0) = (5, 3, 3) := rfl
  have e19 : (F 7)^[16] (5, 3, 3) = (0, 5, 3) := rfl
  have e20 : (F 7)^[16] (0, 5, 3) = (2, 0, 2) := rfl
  have e21 : (F 7)^[16] (2, 0, 2) = (4, 6, 6) := rfl
  have e22 : (F 7)^[7] (4, 6, 6) = (0, 0, 0) := rfl
  rw [show 343 = 7 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22]

lemma advance_2_4 : (F 2)^[4] (0, 0, 0) = (0, 1, 1) := by
  rfl

lemma advance_3_9 : (F 3)^[9] (0, 0, 0) = (0, 2, 2) := by
  rfl

lemma advance_4_32 : (F 4)^[32] (0, 0, 0) = (1, 3, 2) := by
  have e1 : (F 4)^[16] (0, 0, 0) = (3, 1, 0) := rfl
  have e2 : (F 4)^[16] (3, 1, 0) = (1, 3, 2) := rfl
  rw [show 32 = 16 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2]

lemma advance_5_25 : (F 5)^[25] (0, 0, 0) = (1, 3, 1) := by
  have e1 : (F 5)^[16] (0, 0, 0) = (4, 0, 4) := rfl
  have e2 : (F 5)^[9] (4, 0, 4) = (1, 3, 1) := rfl
  rw [show 25 = 9 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2]

lemma advance_6_108 : (F 6)^[108] (0, 0, 0) = (2, 5, 3) := by
  have e1 : (F 6)^[16] (0, 0, 0) = (4, 5, 5) := rfl
  have e2 : (F 6)^[16] (4, 5, 5) = (4, 1, 2) := rfl
  have e3 : (F 6)^[16] (4, 1, 2) = (4, 5, 2) := rfl
  have e4 : (F 6)^[16] (4, 5, 2) = (2, 1, 2) := rfl
  have e5 : (F 6)^[16] (2, 1, 2) = (4, 1, 5) := rfl
  have e6 : (F 6)^[16] (4, 1, 5) = (5, 1, 2) := rfl
  have e7 : (F 6)^[12] (5, 1, 2) = (2, 5, 3) := rfl
  rw [show 108 = 12 + 16 + 16 + 16 + 16 + 16 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2, e3, e4, e5, e6, e7]

lemma advance_6_72 : (F 6)^[72] (0, 0, 0) = (4, 3, 3) := by
  have e1 : (F 6)^[16] (0, 0, 0) = (4, 5, 5) := rfl
  have e2 : (F 6)^[16] (4, 5, 5) = (4, 1, 2) := rfl
  have e3 : (F 6)^[16] (4, 1, 2) = (4, 5, 2) := rfl
  have e4 : (F 6)^[16] (4, 5, 2) = (2, 1, 2) := rfl
  have e5 : (F 6)^[8] (2, 1, 2) = (4, 3, 3) := rfl
  rw [show 72 = 8 + 16 + 16 + 16 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2, e3, e4, e5]

lemma advance_7_49 : (F 7)^[49] (0, 0, 0) = (6, 0, 5) := by
  have e1 : (F 7)^[16] (0, 0, 0) = (4, 5, 5) := rfl
  have e2 : (F 7)^[16] (4, 5, 5) = (3, 1, 2) := rfl
  have e3 : (F 7)^[16] (3, 1, 2) = (5, 6, 0) := rfl
  have e4 : (F 7)^[1] (5, 6, 0) = (6, 0, 5) := rfl
  rw [show 49 = 1 + 16 + 16 + 16 by rfl]
  simp only [Function.iterate_add_apply, e1, e2, e3, e4]

def Fu (m : ℕ) : Prop :=
  ∀ x : ZMod m × ZMod m × ZMod m, ∃ k : ℕ, (step m)^[k] (0,0,0) = x

lemma small_full {m : ℕ} (hm : 1 ≤ m) (hb : m < 8) : Fu m := by
  let _ : NeZero m := ⟨by omega⟩
  apply full_of_prime_checks
  · interval_cases m
    · exact advance_1_1
    · exact advance_2_8
    · exact advance_3_27
    · exact advance_4_64
    · exact advance_5_125
    · exact advance_6_216
    · exact advance_7_343
  · intro p prime pd
    have lower := prime.two_le
    have upper := Nat.le_of_dvd (by omega : 0 < m) pd
    interval_cases m <;> interval_cases p <;> norm_num at prime <;> norm_num at pd
    · rw [show 2^3/2=4 by rfl, advance_2_4]; decide
    · rw [show 3^3/3=9 by rfl, advance_3_9]; decide
    · rw [show 4^3/2=32 by rfl, advance_4_32]; decide
    · rw [show 5^3/5=25 by rfl, advance_5_25]; decide
    · rw [show 6^3/2=108 by rfl, advance_6_108]; decide
    · rw [show 6^3/3=72 by rfl, advance_6_72]; decide
    · rw [show 7^3/7=49 by rfl, advance_7_49]; decide

lemma full_from_square {m h : ℕ} [NeZero m] {next : ℕ → ℕ → ℕ × ℕ}
    (hm : h ≤ m)
    (triangles : NT m)
    (enter : ∀ p q, IS m p q → TL m h p q)
    (move : ∀ p q, p < h → q < h →
      R m (p,q,0) ((next p q).1,(next p q).2,0))
    (connected : ∀ P : ℕ → ℕ → Prop, P 0 0 →
      (∀ p q, p < h → q < h → (P p q ↔ P (next p q).1 (next p q).2)) →
      ∀ p q, p < h → q < h → P p q) : Fu m := by
  let inOrbit := λ p q ↦ R m (0,0,0) (p,q,0)
  have pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have allLow : ∀ p q, p < h → q < h → inOrbit p q := by
    apply connected inOrbit (R.refl _ _)
    intro p q hp hq
    have r := move p q hp hq
    have start : Bd m (p,q,0) := ⟨lt_of_lt_of_le hp hm,lt_of_lt_of_le hq hm,pos⟩
    have finish : Bd m ((next p q).1,(next p q).2,0) := by
      obtain ⟨k, eq⟩ := r
      rw [← eq]
      exact fiB start k
    exact ⟨λ h ↦ h.trans r, λ h ↦ h.trans (r.symm start finish)⟩
  intro x
  have bounded := brB x
  obtain ⟨p,q,hp,hq,hu,walk⟩ := rp triangles bounded
  obtain ⟨a,b,ha,hb,tail⟩ := enter p q ⟨hp,hq,hu⟩
  have boundLow : Bd m (a,b,0) := ⟨lt_of_lt_of_le ha hm,lt_of_lt_of_le hb hm,pos⟩
  obtain ⟨k,eq⟩ := (allLow a b ha hb).trans ((walk.trans tail).symm bounded boundLow)
  refine ⟨k, ?_⟩
  have H := ci (m:=m) (s:=(0,0,0)) ⟨pos,pos,pos⟩ k
  rw [eq, cb] at H
  simpa only [cs, Nat.cast_zero] using H.symm

lemma full_even {h : ℕ} (hh : 4 ≤ h) : Fu (2*h) := by
  let _ : NeZero (2*h) := ⟨by omega⟩
  refine full_from_square (h:=h) (next:=L h) (by omega) (ntE h)
    (λ _ _ hs ↦ reL hh hs) ?_ (even_square_connected hh)
  intro p q hp hq
  have hs : IS (2*h) p q :=
    ⟨by omega, by omega, (ev1).2 (by omega)⟩
  exact reach_evenLow hh hs hp hq

lemma full_odd {h : ℕ} (hh : 4 ≤ h) : Fu (2*h+1) := by
  let _ : NeZero (2*h+1) := ⟨by omega⟩
  refine full_from_square (h:=h) (next:=M h) (by omega) (ntO h (by omega))
    (λ _ _ hs ↦ roL hh hs) ?_ (odd_square_connected hh)
  intro p q hp hq
  have hs : IS (2*h+1) p q :=
    ⟨by omega, by omega, (o1).2 (by omega)⟩
  exact reach_oddLow hh hs hp hq

end OMA.Mo510810

open OMA.Mo510810

theorem OMA.solution : type_of% @OMA.S_mo_510810.main := by
  intro m hm
  change Fu m
  by_cases small : m < 8
  · exact small_full hm small
  have large : 8 ≤ m := by omega
  obtain ⟨h, eh⟩ : ∃ h : ℕ, m = 2*h ∨ m = 2*h+1 := ⟨m/2, by omega⟩
  rcases eh with rfl | rfl
  · exact full_even (by omega)
  · exact full_odd (by omega)
