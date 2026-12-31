import OMAStatements.S_oeis_a326823

-- Reduction oeis-a326823.R3 of the square-addition iteration problem
-- Credit: @thatoneguy006
-- Thanks to @PianothShaveck for gap halving, @MacChan1203 (R1) for transfer
-- through meetings, and @Digital-ZEL (R2) for same-band induction on starts.
-- Here the induction uses only even peaks s²-d with s,d odd and 0<d<s.

namespace OMA.R_oeis_a326823_R3

open OMA.S_oeis_a326823 Function

/-- After one halving, an addition crosses or lands on s². Find a meeting
with a lower peak or a peak with a smaller gap at s. -/
def H1 : Prop :=
  ∀ s d : ℕ, 7 ≤ s → s % 2 = 1 → 0 < d → d < s → d % 2 = 1 →
    let y := (s^2 - d) / 2
    let t := y.sqrt + 1
    y % 2 = 1 → t % 2 = 0 → s^2 + d ≤ 2*t^2 →
      ∃ r e i j : ℕ, r % 2 = 1 ∧ 0 < e ∧ e < r ∧ e % 2 = 1 ∧
        (r < s ∨ (r = s ∧ e < d)) ∧ f^[i] (y + t^2) = f^[j] (r^2 - e)

/-- Two initial halvings. Odd quarters with odd upper root are omitted. -/
def H2 : Prop :=
  ∀ s d : ℕ, 7 ≤ s → s % 2 = 1 → 0 < d → d < s → d % 2 = 1 →
    (s^2 - d) % 4 = 0 →
    let x := (s^2 - d) / 4
    (x % 2 = 0 ∨ (x.sqrt + 1) % 2 = 0) →
      ∃ r e i j : ℕ, r % 2 = 1 ∧ 0 < e ∧ e < r ∧ e % 2 = 1 ∧
        (r < s ∨ (r = s ∧ e < d)) ∧ f^[i] x = f^[j] (r^2 - e)

lemma no_double_square (x : ℕ) (hx : 0 < x) (y : ℕ) : y^2 ≠ 2*x^2 := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    intro eq
    have even : y % 2 = 0 := by
      by_contra h
      have ho : y^2 % 2 = 1 := by rw [Nat.pow_mod, show y%2 = 1 by omega]
      omega
    let z := y / 2
    have he : y = 2*z := by dsimp [z]; omega
    rw [he] at eq
    have hzsq : x^2 = 2*z^2 := by nlinarith
    have hz : 0 < z := by
      by_contra! h
      have : z = 0 := by omega
      rw [this] at hzsq
      nlinarith
    have hlt : z < x := by
      by_contra! h
      nlinarith [Nat.pow_le_pow_left h 2]
    exact ih z hlt hz x hzsq

-- Along two even-root additions, the upper root doubles exactly.
lemma paired_roots (a r : ℕ → ℕ)
    (hr : ∀ i, r i % 2 = 0 ∧ (r i - 1)^2 ≤ a i ∧ a i < (r i)^2 ∧
      a (i+1) = a i + (r i)^2)
    (hg : ∀ i, (r i)^2 < a i + 2*r i) (i : ℕ) : r (i+2) = 2*r i := by
  obtain ⟨_, _, hu, e⟩ := hr i
  obtain ⟨_, hl', hu', e'⟩ := hr (i+1)
  obtain ⟨hp, hl'', hu'', _⟩ := hr (i+2)
  have hs : r (i+1) ≤ 2*r i := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left (show 2*r i ≤ r (i+1)-1 by omega) 2
    nlinarith only [hsq, hl', e, hu]
  have hg₀ := hg i
  have hg₁ := hg (i+1)
  have up : r (i+2) ≤ 2*r i + 1 := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left (show 2*r i+1 ≤ r (i+2)-1 by omega) 2
    nlinarith only [hsq, hl'', hu, e, e', hg₁, hs]
  have lo : r i ≤ r (i+2) := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left h.le 2
    change a (i+2) = a (i+1) + (r (i+1))^2 at e'
    omega
  have low : 2*r i ≤ r (i+2) := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left (show r (i+2)+2 ≤ 2*r i by omega) 2
    nlinarith only [hsq, lo, hu'', hu', e, e', hg₀]
  omega

lemma no_escape :
    ¬ ∃ a r : ℕ → ℕ, ∀ i : ℕ, a i % 2 = 1 ∧ r i % 2 = 0 ∧
      (r i - 1)^2 ≤ a i ∧ a i < (r i)^2 ∧ a (i+1) = a i + (r i)^2 := by
  rintro ⟨a, r, ha⟩
  have hr (i : ℕ) := (ha i).2
  have hp (i : ℕ) : 0 < r i := by
    by_contra! h
    have he : r i = 0 := by omega
    have hu := (hr i).2.2.1
    rw [he] at hu
    norm_num at hu
  have hg (i : ℕ) : (r i)^2 < a i + 2*r i := by
    have he : r i - 1 + 1 = r i := Nat.sub_add_cancel (hp i)
    rw [← he]
    nlinarith only [(hr i).2.1]
  have dbl := paired_roots a r hr hg
  let D := fun i : ℕ => Nat.dist ((r (i+1))^2) (2*(r i)^2)
  have bound (i : ℕ) : D i < 4*r i := by
    obtain ⟨_, _, hu, e⟩ := hr i
    obtain ⟨_, hl', hu', _⟩ := hr (i+1)
    have hs : r (i+1) ≤ 2*r i := by
      by_contra! h
      have hsq := Nat.pow_le_pow_left (show 2*r i ≤ r (i+1)-1 by omega) 2
      nlinarith only [hsq, hl', e, hu]
    have h0 := hg i
    have h1 := hg (i+1)
    dsimp [D, Nat.dist]
    omega
  have grow (i : ℕ) : D (i+2) = 4*D i := by
    change Nat.dist ((r ((i+1)+2))^2) (2*(r (i+2))^2) = 4*D i
    rw [dbl (i+1), dbl i, show (2*r (i+1))^2 = 4*(r (i+1))^2 by ring,
      show 2*(2*r i)^2 = 4*(2*(r i)^2) by ring, Nat.dist_mul_left]
  have all (n : ℕ) : ∀ i, (n+1)*D i < 4*r i := by
    induction n with
    | zero => intro i; simpa using bound i
    | succ n ih =>
      intro i
      have h := ih (i+2)
      rw [grow, dbl] at h
      calc
        (n+1+1)*D i ≤ (2*(n+1))*D i := Nat.mul_le_mul_right _ (by omega)
        _ < 4*r i := by nlinarith only [h]
  have hd : D 0 ≠ 0 := by
    intro h
    apply no_double_square (r 0) (hp 0) (r 1)
    dsimp [D, Nat.dist] at h
    omega
  have hlast := all (4*r 0) 0
  have hge := Nat.mul_le_mul_left (4*r 0+1) (show 1 ≤ D 0 by omega)
  omega

lemma square_odd {s : ℕ} (h : s % 2 = 1) : s^2 % 2 = 1 := by
  rw [Nat.pow_mod, h]

lemma access (n : ℕ) (hn : 0 < n) :
    ∃ i : ℕ, f^[i] n % 2 = 1 ∧ ((f^[i] n).sqrt + 1) % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases even : n % 2 = 0
    · obtain ⟨i, hi⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨i+1, ?_⟩
      rw [iterate_succ_apply, show f n = n / 2 by rw [f, if_pos even]]
      exact hi
    by_contra hnothit
    let a := fun i : ℕ => f^[i] n
    let r := fun i => (a i).sqrt + 1
    have even_root (i : ℕ) (hi : a i % 2 = 1) : r i % 2 = 0 := by
      have h : r i % 2 ≠ 1 := fun he => hnothit ⟨i, hi, he⟩
      omega
    have step (i : ℕ) (hi : a i % 2 = 1) : a (i+1) = a i + (r i)^2 := by
      change f^[i+1] n = _
      rw [iterate_succ_apply']
      change f (a i) = a i + ((a i).sqrt + 1)^2
      rw [f, if_neg (by omega)]
    have odd (i : ℕ) : a i % 2 = 1 := by
      induction i with
      | zero => change n % 2 = 1; omega
      | succ i ih =>
        rw [step i ih, Nat.add_mod, ih, Nat.pow_mod, even_root i ih]
    apply no_escape
    refine ⟨a, r, fun i => ⟨odd i, even_root i (odd i), ?_, Nat.lt_succ_sqrt' (a i),
      step i (odd i)⟩⟩
    simpa [r] using Nat.sqrt_le' (a i)

lemma strip (s : ℕ) (hs : s % 2 = 1) (g : ℕ) :
    ∀ x : ℕ, x.sqrt + 1 = s → x + g = s^2 →
      ∃ i d : ℕ, 0 < d ∧ d % 2 = 1 ∧ d ≤ g ∧ (g % 2 = 0 → 2*d ≤ g) ∧
        f^[i] x = s^2 - d := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    intro x hx hg
    have hu : x < (x.sqrt + 1)^2 := Nat.lt_succ_sqrt' x
    rw [hx] at hu
    by_cases hodd : g % 2 = 1
    · refine ⟨0, g, by omega, hodd, le_rfl, by omega, ?_⟩
      rw [iterate_zero_apply]
      omega
    have hs2 := square_odd hs
    have ho : x % 2 = 1 := by omega
    let y := (x + s^2) / 2
    have hxy : x ≤ y := by dsimp [y]; omega
    have hy : y + g / 2 = s^2 := by dsimp [y]; omega
    have hyroot : y.sqrt + 1 = s := by
      have hlow := Nat.sqrt_le_sqrt hxy
      have hhigh : y.sqrt < s := Nat.sqrt_lt'.mpr (by omega)
      omega
    have hff : f (f x) = y := by
      rw [show f x = x + s^2 by rw [f, if_neg (by omega), hx], f, if_pos (by omega)]
    obtain ⟨i, d, hp, hd, hle, _, he⟩ := ih (g/2) (by omega) y hyroot hy
    refine ⟨i+2, d, hp, hd, by omega, by omega, ?_⟩
    rw [iterate_succ_apply, iterate_succ_apply, hff]
    exact he

lemma normalize (x s : ℕ) (ho : x % 2 = 1) (hx : x.sqrt + 1 = s)
    (hs : s % 2 = 1) :
    ∃ i d : ℕ, 0 < d ∧ d < s ∧ d % 2 = 1 ∧ d ≤ s^2 - x ∧ f^[i] x = s^2 - d := by
  have hu : x < (x.sqrt + 1)^2 := Nat.lt_succ_sqrt' x
  rw [hx] at hu
  have hsq := square_odd hs
  have hbound : s^2 < x + 2*s := by rw [← hx]; nlinarith [Nat.sqrt_le' x]
  obtain ⟨i, d, hp, hd, hle, half, he⟩ := strip s hs (s^2 - x) x hx (by omega)
  have hhalf := half (by omega)
  exact ⟨i, d, hp, by omega, hd, hle, he⟩

lemma lower_root {s x : ℕ} (hs : 7 ≤ s) (hx : 2*x ≤ s^2) : x.sqrt + 1 < s := by
  by_contra! h
  have hsq : (s-1)^2 ≤ x :=
    (Nat.pow_le_pow_left (show s-1 ≤ x.sqrt by omega) 2).trans (Nat.sqrt_le' x)
  have he : s - 1 + 1 = s := by omega
  rw [← he] at hx
  nlinarith [Nat.mul_le_mul_left (s-1) (show 6 ≤ s-1 by omega)]

lemma jump (h₁ : H1) (h₂ : H2) (s d : ℕ) (hs : 7 ≤ s) (hos : s % 2 = 1)
    (hp : 0 < d) (hd : d < s) (hod : d % 2 = 1) :
    ∃ r e i j : ℕ, r % 2 = 1 ∧ 0 < e ∧ e < r ∧ e % 2 = 1 ∧
      (r < s ∨ (r = s ∧ e < d)) ∧ f^[i] (s^2 - d) = f^[j] (r^2 - e) := by
  let y := (s^2 - d) / 2
  have hsq := square_odd hos
  have hsd : d < s^2 := by nlinarith
  have heven : (s^2 - d) % 2 = 0 := by omega
  have hy : 2*y + d = s^2 := by dsimp [y]; omega
  have hfirst : f (s^2 - d) = y := by rw [f, if_pos heven]
  by_cases hye : y % 2 = 0
  · let x := (s^2 - d) / 4
    have hfx : f y = x := by rw [f, if_pos hye]; dsimp [x, y]; omega
    by_cases h : x % 2 = 0 ∨ (x.sqrt + 1) % 2 = 0
    · obtain ⟨r, e, i, j, hr, he, her, heo, hl, hm⟩ :=
        h₂ s d hs hos hp hd hod (by omega) h
      refine ⟨r, e, i+2, j, hr, he, her, heo, hl, ?_⟩
      rw [iterate_succ_apply, iterate_succ_apply, hfirst, hfx]
      exact hm
    have hx : (x.sqrt + 1) % 2 = 1 := by omega
    obtain ⟨i, e, he, heq, heo, _, hi⟩ := normalize x _ (by omega) rfl hx
    have hsmall := lower_root (x := x) hs (by dsimp [x]; omega)
    refine ⟨x.sqrt+1, e, i+2, 0, hx, he, heq, heo, Or.inl hsmall, ?_⟩
    rw [iterate_succ_apply, iterate_succ_apply, hfirst, hfx, iterate_zero_apply]
    exact hi
  let t := y.sqrt + 1
  have hyo : y % 2 = 1 := by omega
  by_cases hto : t % 2 = 1
  · obtain ⟨i, e, he, het, heo, _, hi⟩ := normalize y t hyo rfl hto
    have hsmall := lower_root (x := y) hs (by omega)
    refine ⟨t, e, i+1, 0, hto, he, het, heo, Or.inl hsmall, ?_⟩
    rw [iterate_succ_apply, hfirst, iterate_zero_apply]
    exact hi
  have hte : t % 2 = 0 := by omega
  let z := y + t^2
  have hfz : f y = z := by rw [f, if_neg hye]
  by_cases hcross : s^2 + d ≤ 2*t^2
  · obtain ⟨r, e, i, j, hr, he, her, heo, hl, hm⟩ := h₁ s d hs hos hp hd hod hyo hte hcross
    refine ⟨r, e, i+2, j, hr, he, her, heo, hl, ?_⟩
    rw [iterate_succ_apply, iterate_succ_apply, hfirst, hfz]
    exact hm
  have hlt : y < t^2 := Nat.lt_succ_sqrt' y
  have hzo : z % 2 = 1 := by dsimp [z]; rw [Nat.add_mod, hyo, Nat.pow_mod, hte]
  have hz : s^2 - d < z ∧ z < s^2 := by dsimp [z]; omega
  have hzr : z.sqrt + 1 = s := by
    have lu : (s-1)^2 ≤ z := by
      have h : s-1+1 = s := by omega
      have h₀ : s^2 < z + s := by omega
      rw [← h] at h₀
      nlinarith
    have he := Nat.le_sqrt'.mpr lu
    have hu : z.sqrt < s := Nat.sqrt_lt'.mpr hz.2
    omega
  obtain ⟨i, e, he, hes, heo, hle, hi⟩ := normalize z s hzo hzr hos
  refine ⟨s, e, i+2, 0, hos, he, hes, heo, Or.inr ⟨rfl, by omega⟩, ?_⟩
  rw [iterate_succ_apply, iterate_succ_apply, hfirst, hfz, iterate_zero_apply]
  exact hi

-- Both target values return, so we may discard any finite prefix.
lemma along (x k : ℕ) :
    (∃ i : ℕ, f^[i] x = 1 ∨ f^[i] x = 11) ↔
    (∃ i : ℕ, f^[i] (f^[k] x) = 1 ∨ f^[i] (f^[k] x) = 11) := by
  induction k generalizing x with
  | zero => exact Iff.rfl
  | succ k ih =>
    rw [iterate_succ_apply, ← ih (f x)]
    constructor
    · rintro ⟨(_ | i), hi⟩
      · change x = 1 ∨ x = 11 at hi
        rcases hi with rfl | rfl
        · exact ⟨7, Or.inl (by decide +kernel)⟩
        · exact ⟨16, Or.inr (by decide +kernel)⟩
      · exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i+1, hi⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a326823.main := by
  intro h₁ h₂
  have peaks : ∀ s d : ℕ, s % 2 = 1 → 0 < d → d < s → d % 2 = 1 →
      ∃ i : ℕ, f^[i] (s^2 - d) = 1 ∨ f^[i] (s^2 - d) = 11 := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s lower =>
      intro d
      induction d using Nat.strong_induction_on with
      | h d smaller =>
        intro hos hp hd hod
        by_cases hs : 7 ≤ s
        · obtain ⟨r, e, i, j, hr, he, her, heo, hl, hm⟩ := jump h₁ h₂ s d hs hos hp hd hod
          apply (along _ i).mpr
          rw [hm]
          apply (along _ j).mp
          rcases hl with h | ⟨rfl, h⟩
          · exact lower r h e hr he her heo
          · exact smaller e h hr he her heo
        have cases' : (s = 3 ∧ d = 1) ∨ (s = 5 ∧ d = 1) ∨ (s = 5 ∧ d = 3) := by omega
        rcases cases' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨3, Or.inl (by decide +kernel)⟩
        · exact ⟨9, Or.inl (by decide +kernel)⟩
        · exact ⟨1, Or.inr (by decide +kernel)⟩
  intro n hn
  obtain ⟨i, hi, hs⟩ := access n hn
  obtain ⟨j, d, hp, hd, ho, _, he⟩ := normalize (f^[i] n) _ hi rfl hs
  apply (along n i).mpr
  apply (along _ j).mpr
  rw [he]
  exact peaks _ d hs hp hd ho

end OMA.R_oeis_a326823_R3
