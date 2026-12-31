import OMAStatements.S_oeis_a361747
import Mathlib

namespace OMA.S_oeis_a361747

open scoped Classical
open List

def M (d : ℕ) : ℕ := (3 ^ d - 1) / 2

lemma tm (d : ℕ) : 2 * M d + 1 = 3 ^ d := by
  have h1 : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by decide)
  have : 3 ^ d % 2 = 1 := by simp [Nat.pow_mod]
  dsimp [M]
  omega

lemma M0 : M 0 = 0 := by decide
lemma M1 : M 1 = 1 := by decide
lemma M2 : M 2 = 4 := by decide
lemma M3 : M 3 = 13 := by decide

lemma Msc (d : ℕ) : M (d + 1) = 3 * M d + 1 := by
  have h1 := tm d
  have h2 := tm (d + 1)
  rw [pow_succ] at h2
  omega

lemma Ms : StrictMono M :=
  strictMono_nat_of_lt_succ fun d => by rw [Msc]; omega

lemma M13 {d : ℕ} (hd : 3 ≤ d) : 13 ≤ M d := by
  have := Ms.monotone hd
  rwa [M3] at this

lemma b0 : bt 0 = [] := by rw [bt]

lemma bs (n : ℕ) :
    bt (n + 1) =
      if (n + 1) % 3 = 2 then -1 :: bt ((n + 2) / 3)
      else ((n + 1) % 3 : ℕ) :: bt ((n + 1) / 3) := by
  conv_lhs => rw [bt]

lemma bM (d : ℕ) : bt (M d) = replicate d (1 : ℤ) := by
  induction d with
  | zero => simp [M0, b0]
  | succ d ih =>
    have hM : M (d + 1) = 3 * M d + 1 := Msc d
    rw [hM, bs]
    have hmd : (3 * M d + 1) % 3 = 1 := by omega
    have hdv : (3 * M d + 1) / 3 = M d := by omega
    simp [hmd, hdv, ih, replicate_succ]

lemma bM1 (d : ℕ) :
    bt (M d + 1) = replicate d (-1 : ℤ) ++ [1] := by
  induction d with
  | zero =>
    rw [M0, bs]
    simp [b0]
  | succ d ih =>
    have hM : M (d + 1) + 1 = (3 * M d + 1) + 1 := by rw [Msc]
    rw [hM, bs]
    have hmd : (3 * M d + 1 + 1) % 3 = 2 := by omega
    have hdv : (3 * M d + 1 + 2) / 3 = M d + 1 := by omega
    simp [hmd, hdv, ih, replicate_succ]

lemma bS2 (d : ℕ) :
    bt (M (d + 1) + 2) = (0 : ℤ) :: bt (M d + 1) := by
  have hM : M (d + 1) + 2 = (3 * M d + 2) + 1 := by rw [Msc]
  rw [hM, bs]
  have hmd : (3 * M d + 2 + 1) % 3 = 0 := by omega
  have hdv : (3 * M d + 2 + 1) / 3 = M d + 1 := by omega
  simp [hmd, hdv]

lemma bS3 (d : ℕ) :
    bt (M (d + 1) + 3) = (1 : ℤ) :: bt (M d + 1) := by
  have hM : M (d + 1) + 3 = (3 * M d + 3) + 1 := by rw [Msc]
  rw [hM, bs]
  have hmd : (3 * M d + 3 + 1) % 3 = 1 := by omega
  have hdv : (3 * M d + 3 + 1) / 3 = M d + 1 := by omega
  simp [hmd, hdv]

lemma btt (d : ℕ) :
    ∀ k : ℕ, M d < k → k ≤ M (d + 1) → (bt k).length = d + 1 ∧ (bt k)[d]? = some (1 : ℤ) := by
  induction d with
  | zero =>
    intro k h1 h2
    rw [M0] at h1
    rw [M1] at h2
    have hk : k = 1 := by omega
    subst hk
    rw [bs]
    simp [b0]
  | succ d ih =>
    intro k h1 h2
    have hM1 : M (d + 1) = 3 * M d + 1 := Msc d
    have hM2 : M (d + 1 + 1) = 3 * M (d + 1) + 1 := Msc (d + 1)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [bs]
    split_ifs with hmd
    · have hlt : M d < (m + 2) / 3 := by omega
      have hle : (m + 2) / 3 ≤ M (d + 1) := by omega
      obtain ⟨hln, hg⟩ := ih ((m + 2) / 3) hlt hle
      exact ⟨by simp [hln], by simp [hg]⟩
    · have hlt : M d < (m + 1) / 3 := by omega
      have hle : (m + 1) / 3 ≤ M (d + 1) := by omega
      obtain ⟨hln, hg⟩ := ih ((m + 1) / 3) hlt hle
      exact ⟨by simp [hln], by simp [hg]⟩

lemma zg {α β : Type*} :
    ∀ (l₁ : List α) (l₂ : List β) (i : ℕ),
      (l₁.zip l₂)[i]? = match l₁[i]?, l₂[i]? with
        | some a, some b => some (a, b)
        | _, _ => none
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | _ :: _, _ :: _, 0 => rfl
  | _ :: t₁, _ :: t₂, i + 1 => zg t₁ t₂ i

lemma sg {x y : ℕ} {i : ℕ} {v : ℤ}
    (hx : (bt x)[i]? = some v) (hy : (bt y)[i]? = some v) : Share x y := by
  refine ⟨(v, v), ?_, rfl⟩
  rw [mem_iff_getElem?]
  exact ⟨i, by rw [zg, hx, hy]⟩

lemma sb {d x y : ℕ}
    (hx1 : M d < x) (hx2 : x ≤ M (d + 1))
    (hy1 : M d < y) (hy2 : y ≤ M (d + 1)) : Share x y :=
  sg (btt d x hx1 hx2).2 (btt d y hy1 hy2).2

lemma nA1 {d : ℕ} : ¬ Share (M d) (M d + 1) := by
  rintro ⟨⟨u, v⟩, hm, huv⟩
  rw [bM, bM1] at hm
  rw [mem_iff_getElem?] at hm
  obtain ⟨i, hi⟩ := hm
  rw [zg] at hi
  by_cases hid : i < d
  · have h1 : (replicate d (1 : ℤ))[i]? = some 1 := by simp [hid]
    have h2 : (replicate d (-1 : ℤ) ++ [1])[i]? = some (-1) := by
      rw [getElem?_append_left (by simp [hid])]
      simp [hid]
    rw [h1, h2] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    omega
  · have h1 : (replicate d (1 : ℤ))[i]? = none := by simp [hid]
    rw [h1] at hi
    simp at hi

lemma nA2 {d : ℕ} (hd : 1 ≤ d) : ¬ Share (M d) (M d + 2) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rintro ⟨⟨u, v⟩, hm, huv⟩
  rw [bM, bS2, bM1] at hm
  rw [mem_iff_getElem?] at hm
  obtain ⟨i, hi⟩ := hm
  rw [zg] at hi
  cases i with
  | zero =>
    simp [replicate_succ] at hi
    omega
  | succ j =>
    by_cases hje : j < e
    · have h1 : (replicate (e + 1) (1 : ℤ))[j + 1]? = some 1 := by simp [hje]
      have h2 : ((0 : ℤ) :: (replicate e (-1 : ℤ) ++ [1]))[j + 1]? = some (-1) := by
        simp only [getElem?_cons_succ]
        rw [getElem?_append_left (by simp [hje])]
        simp [hje]
      rw [h1, h2] at hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      omega
    · have h1 : (replicate (e + 1) (1 : ℤ))[j + 1]? = none := by
        simp [getElem?_replicate]
        omega
      rw [h1] at hi
      simp at hi

lemma sA3 {d : ℕ} (hd : 1 ≤ d) : Share (M d) (M d + 3) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  refine sg (i := 0) (v := 1) ?_ ?_
  · rw [bM, replicate_succ]; rfl
  · rw [bS3]; rfl

lemma nl {l : List ℕ} {m : ℕ}
    (hpos : 0 < m) (hnot : m ∉ l) (hsh : Share (l.headD 0) m)
    (hmin : ∀ c : ℕ, 0 < c → c ∉ l → Share (l.headD 0) c → m ≤ c) :
    next l = m := by
  unfold next
  exact IsLeast.csInf_eq ⟨⟨hpos, hnot, hsh⟩, fun c ⟨hc1, hc2, hc3⟩ => hmin c hc1 hc2 hc3⟩

lemma b1 : bt 1 = [1] := by rw [bs]; simp [b0]
lemma b2 : bt 2 = [-1, 1] := by rw [bs]; simp [b1]
lemma b3 : bt 3 = [0, 1] := by rw [bs]; simp [b1]
lemma b4 : bt 4 = [1, 1] := by rw [bs]; simp [b1]
lemma b5 : bt 5 = [-1, -1, 1] := by rw [bs]; simp [b2]
lemma b6 : bt 6 = [0, -1, 1] := by rw [bs]; simp [b2]
lemma b7 : bt 7 = [1, -1, 1] := by rw [bs]; simp [b2]

lemma n0 : next [1] = 4 := by
  apply nl (by decide) (by decide)
  · simp only [headD_cons, Share, b1, b4]; exact ⟨(1, 1), by simp, rfl⟩
  · intro c hc1 hc2 hc3
    by_contra hlt
    push Not at hlt
    interval_cases c
    · simp at hc2
    · simp only [headD_cons, Share, b1, b2] at hc3; rcases hc3 with ⟨p, hp, heq⟩; simp at hp; subst hp; omega
    · simp only [headD_cons, Share, b1, b3] at hc3; rcases hc3 with ⟨p, hp, heq⟩; simp at hp; subst hp; omega

lemma n1 : next [4, 1] = 2 := by
  apply nl (by decide) (by decide)
  · simp only [headD_cons, Share, b4, b2]; exact ⟨(1, 1), by simp, rfl⟩
  · intro c hc1 hc2 _
    by_contra hlt; push Not at hlt; interval_cases c; simp at hc2

lemma n2 : next [2, 4, 1] = 3 := by
  apply nl (by decide) (by decide)
  · simp only [headD_cons, Share, b2, b3]; exact ⟨(1, 1), by simp, rfl⟩
  · intro c hc1 hc2 _
    by_contra hlt; push Not at hlt; interval_cases c <;> simp at hc2

lemma n3 : next [3, 2, 4, 1] = 6 := by
  apply nl (by decide) (by decide)
  · simp only [headD_cons, Share, b3, b6]; exact ⟨(0, 0), by simp, rfl⟩
  · intro c hc1 hc2 hc3
    by_contra hlt; push Not at hlt; interval_cases c
    · simp at hc2
    · simp at hc2
    · simp at hc2
    · simp at hc2
    · simp only [headD_cons, Share, b3, b5] at hc3
      rcases hc3 with ⟨p, hp, heq⟩; simp at hp
      rcases hp with rfl | rfl <;> omega

lemma n4 : next [6, 3, 2, 4, 1] = 5 := by
  apply nl (by decide) (by decide)
  · simp only [headD_cons, Share, b6, b5]; exact ⟨(-1, -1), by simp, rfl⟩
  · intro c hc1 hc2 _
    by_contra hlt; push Not at hlt; interval_cases c <;> simp at hc2

lemma n5 : next [5, 6, 3, 2, 4, 1] = 7 := by
  apply nl (by decide) (by decide)
  · simp only [headD_cons, Share, b5, b7]; exact ⟨(-1, -1), by simp, rfl⟩
  · intro c hc1 hc2 _
    by_contra hlt; push Not at hlt; interval_cases c <;> simp at hc2

lemma t0 : terms 0 = [1] := rfl
lemma t1 : terms 1 = [4, 1] := by rw [terms, t0, n0]
lemma t2 : terms 2 = [2, 4, 1] := by rw [terms, t1, n1]
lemma t3 : terms 3 = [3, 2, 4, 1] := by rw [terms, t2, n2]
lemma t4 : terms 4 = [6, 3, 2, 4, 1] := by rw [terms, t3, n3]
lemma t5 : terms 5 = [5, 6, 3, 2, 4, 1] := by rw [terms, t4, n4]
lemma t6 : terms 6 = [7, 5, 6, 3, 2, 4, 1] := by rw [terms, t5, n5]

lemma a1 : a 1 = 1 := by simp [a, t0]
lemma a2 : a 2 = 4 := by simp [a, t1]
lemma a3 : a 3 = 2 := by simp [a, t2]
lemma a4 : a 4 = 3 := by simp [a, t3]
lemma a5 : a 5 = 6 := by simp [a, t4]
lemma a6 : a 6 = 5 := by simp [a, t5]
lemma a7 : a 7 = 7 := by simp [a, t6]

/-- Generic fixed-point run extension inside a single balanced-ternary block `(M d, M (d + 1)]`. -/
lemma rx {d m0 : ℕ}
    (h0 : M d + 1 ≤ m0)
    (hh : M d < (terms (m0 - 1)).headD 0 ∧ (terms (m0 - 1)).headD 0 ≤ M (d + 1))
    (hm : ∀ c : ℕ, c ∈ terms (m0 - 1) ↔ 1 ≤ c ∧ c ≤ m0) :
    ∀ t : ℕ, m0 + t ≤ M (d + 1) →
      (∀ c : ℕ, c ∈ terms (m0 + t - 1) ↔ 1 ≤ c ∧ c ≤ m0 + t) ∧
      (M d < (terms (m0 + t - 1)).headD 0 ∧ (terms (m0 + t - 1)).headD 0 ≤ M (d + 1)) ∧
      (1 ≤ t → a (m0 + t) = m0 + t) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨by simpa using hm, by simpa using hh, fun h => by omega⟩
  | succ t ih =>
    intro hle
    obtain ⟨ih2, ih1, _⟩ := ih (by omega)
    have hms : m0 + (t + 1) - 1 = (m0 + t - 1) + 1 := by omega
    have hnx : next (terms (m0 + t - 1)) = m0 + t + 1 := by
      apply nl (by omega)
      · rw [ih2]; omega
      · exact sb ih1.1 ih1.2 (by omega) (by omega)
      · intro c hc1 hc2 _
        rw [ih2] at hc2
        omega
    have ht : terms (m0 + (t + 1) - 1) = (m0 + t + 1) :: terms (m0 + t - 1) := by
      rw [hms, terms, hnx]
    refine ⟨?_, ?_, ?_⟩
    · intro c
      rw [ht, mem_cons, ih2]
      omega
    · rw [ht]
      simp only [headD_cons]
      omega
    · intro _
      unfold a
      rw [ht]
      simp only [headD_cons]
      omega

lemma br :
    (∀ k : ℕ, 7 ≤ k → k ≤ 13 → a k = k) ∧
    ((terms (M 3 - 1)).headD 0 = M 3) ∧
    (∀ c : ℕ, c ∈ terms (M 3 - 1) ↔ 1 ≤ c ∧ c ≤ M 3) := by
  have hm6 : ∀ c : ℕ, c ∈ terms (7 - 1) ↔ 1 ≤ c ∧ c ≤ 7 := by
    intro c
    change c ∈ terms 6 ↔ 1 ≤ c ∧ c ≤ 7
    rw [t6]
    simp only [mem_cons, not_mem_nil, or_false]
    omega
  have hh6 : M 2 < (terms (7 - 1)).headD 0 ∧ (terms (7 - 1)).headD 0 ≤ M 3 := by
    change M 2 < (terms 6).headD 0 ∧ (terms 6).headD 0 ≤ M 3
    rw [t6, M2, M3]
    decide
  have hr := rx (d := 2) (m0 := 7) (by rw [M2]; decide) hh6 hm6
  refine ⟨?_, ?_, ?_⟩
  · intro k hk1 hk2
    by_cases hk7 : k = 7
    · subst hk7; exact a7
    · have h := (hr (k - 7) (by rw [M3]; omega)).2.2 (by omega)
      have hke : 7 + (k - 7) = k := by omega
      rwa [hke] at h
  · have h := (hr 6 (by rw [M3])).2.2 (by decide)
    simpa [a, M3] using h
  · have h := (hr 6 (by rw [M3])).1
    simpa [M3] using h

lemma bst {d : ℕ} (hd : 3 ≤ d)
    (hh : (terms (M d - 1)).headD 0 = M d)
    (hm : ∀ c : ℕ, c ∈ terms (M d - 1) ↔ 1 ≤ c ∧ c ≤ M d) :
    a (M d + 1) = M d + 3 ∧
    a (M d + 2) = M d + 1 ∧
    a (M d + 3) = M d + 2 ∧
    (∀ k : ℕ, M d + 4 ≤ k → k ≤ M (d + 1) → a k = k) ∧
    (terms (M (d + 1) - 1)).headD 0 = M (d + 1) ∧
    (∀ c : ℕ, c ∈ terms (M (d + 1) - 1) ↔ 1 ≤ c ∧ c ≤ M (d + 1)) := by
  have hM : 13 ≤ M d := M13 hd
  have hMq : M (d + 1) = 3 * M d + 1 := Msc d
  have hn1 : next (terms (M d - 1)) = M d + 3 := by
    apply nl (by omega)
    · rw [hm]; omega
    · rw [hh]; exact sA3 (by omega)
    · intro c hc1 hc2 hc3
      rw [hm] at hc2
      rw [hh] at hc3
      have hne1 : c ≠ M d + 1 := by rintro rfl; exact nA1 hc3
      have hne2 : c ≠ M d + 2 := by rintro rfl; exact nA2 (by omega) hc3
      omega
  have ht1 : terms (M d) = (M d + 3) :: terms (M d - 1) := by
    have hsb : M d = (M d - 1) + 1 := by omega
    conv_lhs => rw [hsb, terms]
    rw [hn1]
  have hn2 : next (terms (M d)) = M d + 1 := by
    apply nl (by omega)
    · rw [ht1, mem_cons, hm]; omega
    · rw [ht1, headD_cons]
      exact sb (d := d) (by omega) (by omega) (by omega) (by omega)
    · intro c hc1 hc2 _
      rw [ht1, mem_cons, hm] at hc2
      omega
  have ht2 : terms (M d + 1) = (M d + 1) :: (M d + 3) :: terms (M d - 1) := by
    rw [terms, hn2, ht1]
  have hn3 : next (terms (M d + 1)) = M d + 2 := by
    apply nl (by omega)
    · rw [ht2, mem_cons, mem_cons, hm]; omega
    · rw [ht2, headD_cons]
      exact sb (d := d) (by omega) (by omega) (by omega) (by omega)
    · intro c hc1 hc2 _
      rw [ht2, mem_cons, mem_cons, hm] at hc2
      omega
  have ht3 : terms (M d + 2) = (M d + 2) :: (M d + 1) :: (M d + 3) :: terms (M d - 1) := by
    rw [terms, hn3, ht2]
  have hm3 : ∀ c : ℕ, c ∈ terms (M d + 3 - 1) ↔ 1 ≤ c ∧ c ≤ M d + 3 := by
    intro c
    have : M d + 3 - 1 = M d + 2 := by omega
    rw [this, ht3, mem_cons, mem_cons, mem_cons, hm]
    omega
  have hh3 : M d < (terms (M d + 3 - 1)).headD 0 ∧ (terms (M d + 3 - 1)).headD 0 ≤ M (d + 1) := by
    have : M d + 3 - 1 = M d + 2 := by omega
    rw [this, ht3, headD_cons]
    omega
  have hr := rx (d := d) (m0 := M d + 3) (by omega) hh3 hm3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold a; simp [ht1]
  · unfold a; simp [ht2]
  · unfold a; simp [ht3]
  · intro k hk1 hk2
    have h := (hr (k - (M d + 3)) (by omega)).2.2 (by omega)
    have hke : M d + 3 + (k - (M d + 3)) = k := by omega
    rwa [hke] at h
  · have h := (hr (M (d + 1) - (M d + 3)) (by omega)).2.2 (by omega)
    have hEq : M d + 3 + (M (d + 1) - (M d + 3)) = M (d + 1) := by omega
    rw [hEq] at h
    exact h
  · have h := (hr (M (d + 1) - (M d + 3)) (by omega)).1
    have hEq : M d + 3 + (M (d + 1) - (M d + 3)) = M (d + 1) := by omega
    rwa [hEq] at h

lemma bi (d : ℕ) (hd : 3 ≤ d) :
    (terms (M d - 1)).headD 0 = M d ∧
    (∀ c : ℕ, c ∈ terms (M d - 1) ↔ 1 ≤ c ∧ c ≤ M d) := by
  induction d, hd using Nat.le_induction with
  | base => exact ⟨br.2.1, br.2.2⟩
  | succ d hd ih =>
    have hs := bst hd ih.1 ih.2
    exact ⟨hs.2.2.2.2.1, hs.2.2.2.2.2⟩

lemma bv {d : ℕ} (hd : 3 ≤ d) :
    a (M d + 1) = M d + 3 ∧
    a (M d + 2) = M d + 1 ∧
    a (M d + 3) = M d + 2 ∧
    (∀ k : ℕ, M d + 4 ≤ k → k ≤ M (d + 1) → a k = k) := by
  have hi := bi d hd
  have hs := bst hd hi.1 hi.2
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

def sA : ℕ → ℕ
  | 0 => 7
  | j + 1 => M (j + 3) + 4

lemma sAm : StrictMono sA := by
  apply strictMono_nat_of_lt_succ
  intro j
  cases j with
  | zero => simp [sA, M3]
  | succ j =>
    simp only [sA]
    have := Ms (show j + 3 < j + 1 + 3 by omega)
    omega

lemma lM (n : ℕ) : n ≤ M (n + 1) := by
  induction n with
  | zero => rw [M1]; omega
  | succ n ih => rw [Msc]; omega

lemma eb {n : ℕ} (hn : 13 < n) :
    ∃ d : ℕ, 3 ≤ d ∧ M d < n ∧ n ≤ M (d + 1) := by
  have h1 : ∃ d : ℕ, n ≤ M (d + 1) := ⟨n, lM n⟩
  have hle : n ≤ M (Nat.find h1 + 1) := Nat.find_spec h1
  have hlt : M (Nat.find h1) < n := by
    match hfind : Nat.find h1 with
    | 0 => rw [M0]; omega
    | e + 1 =>
      have hmin := Nat.find_min h1 (show e < Nat.find h1 by omega)
      omega
  have hd3 : 3 ≤ Nat.find h1 := by
    by_contra hl3
    push Not at hl3
    have hl2 : Nat.find h1 + 1 ≤ 3 := by omega
    have := Ms.monotone hl2
    rw [M3] at this
    omega
  exact ⟨Nat.find h1, hd3, hlt, hle⟩

lemma si (n : ℕ) : IsStart n ↔ ∃ j : ℕ, n = sA j := by
  constructor
  · intro ⟨hn2, hf, hnf⟩
    by_cases hn13 : n ≤ 13
    · by_cases hn7 : n = 7
      · exact ⟨0, hn7⟩
      · exfalso
        by_cases hlt7 : n < 7
        · interval_cases n
          · exact absurd hf.2 (by rw [a2]; decide)
          · exact absurd hf.2 (by rw [a3]; decide)
          · exact absurd hf.2 (by rw [a4]; decide)
          · exact absurd hf.2 (by rw [a5]; decide)
          · exact absurd hf.2 (by rw [a6]; decide)
        · exact hnf ⟨by omega, br.1 (n - 1) (by omega) (by omega)⟩
    · obtain ⟨d, hd3, hlt, hle⟩ := eb (n := n) (by omega)
      have hbv := bv hd3
      by_cases h1 : n = M d + 1
      · subst h1; exact absurd hf.2 (by rw [hbv.1]; omega)
      · by_cases h2 : n = M d + 2
        · subst h2; exact absurd hf.2 (by rw [hbv.2.1]; omega)
        · by_cases h3 : n = M d + 3
          · subst h3; exact absurd hf.2 (by rw [hbv.2.2.1]; omega)
          · by_cases h4 : n = M d + 4
            · exact ⟨d - 2, by
                have hde : d - 2 = (d - 3) + 1 := by omega
                rw [hde, sA]
                have : d - 3 + 3 = d := by omega
                rw [this]; exact h4⟩
            · exact absurd ⟨by omega, hbv.2.2.2 (n - 1) (by omega) (by omega)⟩ hnf
  · rintro ⟨j, rfl⟩
    cases j with
    | zero =>
      refine ⟨by decide, ⟨by decide, a7⟩, ?_⟩
      rintro ⟨_, h⟩
      simp only [sA] at h
      rw [show (7 - 1 : ℕ) = 6 from rfl, a6] at h
      omega
    | succ j =>
      have hd3 : 3 ≤ j + 3 := by omega
      have hbv := bv hd3
      have hM : 13 ≤ M (j + 3) := M13 hd3
      have hMq : M (j + 3 + 1) = 3 * M (j + 3) + 1 := Msc (j + 3)
      refine ⟨by simp [sA], ⟨by simp [sA], ?_⟩, ?_⟩
      · exact hbv.2.2.2 (M (j + 3) + 4) (by omega) (by omega)
      · rintro ⟨_, h⟩
        have hsb : sA (j + 1) - 1 = M (j + 3) + 3 := by simp [sA]
        rw [hsb, hbv.2.2.1] at h
        omega

lemma scs (j : ℕ) : startCount (sA j) = j + 1 := by
  unfold startCount
  have hEq : (Finset.range (sA j + 1)).filter IsStart =
      (Finset.range (j + 1)).image sA := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, si]
    constructor
    · rintro ⟨hx, ⟨i, rfl⟩⟩
      refine ⟨i, ?_, rfl⟩
      by_contra hge
      push Not at hge
      have hlt : sA j < sA i := sAm (by omega)
      omega
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, ⟨i, rfl⟩⟩
      have := sAm.monotone (show i ≤ j by omega)
      omega
  rw [hEq, Finset.card_image_of_injective _ sAm.injective, Finset.card_range]

end OMA.S_oeis_a361747

open OMA.S_oeis_a361747 in
theorem OMA.solution : type_of% @OMA.S_oeis_a361747.main := by
  intro n k hn hnk hklt
  rw [si] at hn
  obtain ⟨j, rfl⟩ := hn
  rw [scs] at hklt
  have hpw : j + 1 + 2 = j + 3 := by omega
  rw [hpw] at hklt
  have hM := tm (j + 3)
  have hkl : k ≤ M (j + 3) := by omega
  cases j with
  | zero =>
    simp only [sA] at hnk
    rw [M3] at hkl
    exact ⟨by omega, br.1 k (by omega) hkl⟩
  | succ j =>
    simp only [sA] at hnk
    have hd3 : 3 ≤ j + 3 := by omega
    have hbv := bv hd3
    exact ⟨by omega, hbv.2.2.2 k (by omega) hkl⟩
