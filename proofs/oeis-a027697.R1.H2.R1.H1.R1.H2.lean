import OMAReductions.R_oeis_a027697_R1_H2_R1_H1_R1

namespace OMA.A027697Band

open OMA.S_oeis_a027697

def wt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else n % 2 + wt f (n / 2)

theorem wt_eq : ∀ f n : ℕ, n < 2 ^ f → wt f n = s2 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by simp at hn; omega
    subst n
    simp [wt, s2]
  | succ f ih =>
    intro n hn
    by_cases h : n = 0
    · subst n
      simp [wt, s2]
    · have hd : n / 2 < 2 ^ f := by
        rw [pow_succ] at hn
        omega
      rw [wt, if_neg h, ih _ hd]
      simp only [s2]
      rw [Nat.digits_of_two_le_of_pos (b := 2) (by decide) (by omega : 0 < n)]
      have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hm with hm | hm <;> simp [List.filter_cons, hm, Nat.add_comm]

def isp (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 16).all (fun i => decide (n < (i + 2) * (i + 2)) || decide (n % (i + 2) ≠ 0))

theorem isp_eq (n : ℕ) (hn : n ≤ 300) : isp n = true ↔ n.Prime := by
  simp only [isp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hp
    have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hmd := Nat.minFac_dvd n
    have hlow := hm.two_le
    have hupp : n.minFac < 18 := by
      by_contra hc
      have : 18 ≤ n.minFac := by omega
      have := Nat.mul_le_mul this this
      nlinarith
    have t := h (n.minFac - 2) (by omega)
    rw [show n.minFac - 2 + 2 = n.minFac by omega] at t
    rcases t with t | t
    · rw [pow_two] at hs
      omega
    · exact t (Nat.mod_eq_zero_of_dvd hmd)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro i _
    by_cases hs : n < (i + 2) * (i + 2)
    · exact Or.inl hs
    · right
      intro hmod
      have hd : i + 2 ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases (Nat.dvd_prime hp).mp hd with h | h
      · omega
      · nlinarith

def ev (n : ℕ) : Bool := isp n && decide (wt 9 n % 2 = 0)
def od (n : ℕ) : Bool := isp n && decide (wt 9 n % 2 = 1)

theorem ev_eq (n : ℕ) (hn : n ≤ 300) : ev n = true ↔ n.Prime ∧ Even (s2 n) := by
  have hw := wt_eq 9 n (by norm_num; omega)
  simp [ev, isp_eq n hn, hw, Nat.even_iff]

theorem od_eq (n : ℕ) (hn : n ≤ 300) : od n = true ↔ n.Prime ∧ Odd (s2 n) := by
  have hw := wt_eq 9 n (by norm_num; omega)
  simp [od, isp_eq n hn, hw, Nat.odd_iff]

def cnt (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cnt p n + if p n then 1 else 0

theorem cnt_eq (p : ℕ → Bool) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ n, n ≤ 300 → (p n = true ↔ P n)) :
    ∀ n, n ≤ 301 → cnt p n = Nat.count P n := by
  intro n
  induction n with
  | zero => intro _; simp [cnt]
  | succ n ih =>
    intro hn
    rw [cnt, Nat.count_succ, ih (by omega)]
    have := h n (by omega)
    by_cases hp : P n
    · rw [if_pos (this.mpr hp), if_pos hp]
    · rw [if_neg (fun hh => hp (this.mp hh)), if_neg hp]

def scan : ℕ → ℕ × ℕ × Bool
  | 0 => (0, 0, true)
  | n + 1 =>
    let s := scan n
    (s.1 + (if ev n then 1 else 0),
     s.2.1 + (if od n then 1 else 0),
     s.2.2 && (if ev n then decide (s.1 = 1 ∨ s.1 < s.2.1) else true))

theorem scan_counts : ∀ n, (scan n).1 = cnt ev n ∧ (scan n).2.1 = cnt od n := by
  intro n
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp [scan, cnt, ih.1, ih.2]

def cond (n : ℕ) : Prop :=
  ev n = true → cnt ev n ≠ 1 → cnt ev n < cnt od n

theorem scan_sound : ∀ N, (scan N).2.2 = true → ∀ n < N, cond n := by
  intro N
  induction N with
  | zero =>
    intro _ n hn
    omega
  | succ N ih =>
    intro h n hn
    simp only [scan, Bool.and_eq_true] at h
    by_cases he : n = N
    · subst n
      intro hev hne
      have t := h.2
      rw [if_pos hev] at t
      have t' := of_decide_eq_true t
      rw [(scan_counts N).1, (scan_counts N).2] at t'
      exact t'.resolve_left hne
    · exact ih h.1 n (by omega)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem tab : (scan 301).2.2 = true := by
  decide +kernel

end OMA.A027697Band

open OMA.A027697Band in
theorem OMA.solution : OMA.R_oeis_a027697_R1_H2_R1_H1_R1.H2 := by
  delta OMA.R_oeis_a027697_R1_H2_R1_H1_R1.H2
  intro x hlo hhi hx hne
  have ht : cond x := scan_sound 301 tab x (by omega)
  have he : cnt ev x = Nat.count (fun p => p.Prime ∧ Even (OMA.S_oeis_a027697.s2 p)) x :=
    cnt_eq ev _ (fun n hn => ev_eq n hn) x (by omega)
  have ho : cnt od x = Nat.count (fun p => p.Prime ∧ Odd (OMA.S_oeis_a027697.s2 p)) x :=
    cnt_eq od _ (fun n hn => od_eq n hn) x (by omega)
  have h := ht ((ev_eq x (by omega)).mpr hx) (by rw [he]; exact hne)
  rwa [he, ho] at h
