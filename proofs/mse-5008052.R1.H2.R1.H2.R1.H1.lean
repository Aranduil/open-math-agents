import OMAReductions.R_mse_5008052_R1_H2_R1_H2_R1

namespace OMA.P_mse_5008052_H1

theorem ckd1 (ν0 : _) (h : Nat.Prime ν0 := by norm_num) :
    Nat.Prime ν0 := h

def hp_q_30011 := ckd1 2389
def hp_q_30047 := ckd1 229
def hp_q_30059 := ckd1 2341
def hp_q_30071 := ckd1 1613
def hp_q_30091 := ckd1 2309
def hp_q_30103 := ckd1 173
def hp_q_30119 := ckd1 157
def hp_q_30139 := ckd1 137
def hp_q_30187 := ckd1 89
def hp_q_30203 := ckd1 73
def hp_q_30211 := ckd1 6653
def hp_q_30223 := ckd1 53
def hp_q_30259 := ckd1 17
def hp_q_30271 := ckd1 5

lemma prime_mem (p : ℕ) (hp : p.Prime) (h1 : 30001 ≤ p) (h2 : p ≤ 30300) (hm : p % 4 ≠ 1) :
    p ∈ ([30011, 30047, 30059, 30071, 30091, 30103, 30119, 30139, 30187, 30203, 30211, 30223, 30259, 30271] : List ℕ) := by
  by_contra hnot
  have : ∀ x : ℕ, 30001 ≤ x → x ≤ 30300 → x % 4 ≠ 1 → x ∉ ([30011, 30047, 30059, 30071, 30091, 30103, 30119, 30139, 30187, 30203, 30211, 30223, 30259, 30271] : List ℕ) → ¬ x.Prime := by
    intro x hx1 hx2 hxm hxnot
    interval_cases x <;> first | (exfalso; exact hxm (by decide)) | (exfalso; apply hxnot; decide) | norm_num
  exact this p h1 h2 hm hnot hp

end OMA.P_mse_5008052_H1

open OMA.P_mse_5008052_H1 in
theorem OMA.solution : OMA.R_mse_5008052_R1_H2_R1_H2_R1.H1 := by
  intro p hp hp1 hp2 hm
  have hmem := prime_mem p hp (by omega) hp2 hm
  by_cases h30011 : p = 30011
  · subst h30011; exact ⟨(180 : ℤ), 2389, hp_q_30011, by norm_num⟩
  by_cases h30047 : p = 30047
  · subst h30047; exact ⟨(174 : ℤ), 229, hp_q_30047, by norm_num⟩
  by_cases h30059 : p = 30059
  · subst h30059; exact ⟨(180 : ℤ), 2341, hp_q_30059, by norm_num⟩
  by_cases h30071 : p = 30071
  · subst h30071; exact ⟨(178 : ℤ), 1613, hp_q_30071, by norm_num⟩
  by_cases h30091 : p = 30091
  · subst h30091; exact ⟨(180 : ℤ), 2309, hp_q_30091, by norm_num⟩
  by_cases h30103 : p = 30103
  · subst h30103; exact ⟨(174 : ℤ), 173, hp_q_30103, by norm_num⟩
  by_cases h30119 : p = 30119
  · subst h30119; exact ⟨(174 : ℤ), 157, hp_q_30119, by norm_num⟩
  by_cases h30139 : p = 30139
  · subst h30139; exact ⟨(174 : ℤ), 137, hp_q_30139, by norm_num⟩
  by_cases h30187 : p = 30187
  · subst h30187; exact ⟨(174 : ℤ), 89, hp_q_30187, by norm_num⟩
  by_cases h30203 : p = 30203
  · subst h30203; exact ⟨(174 : ℤ), 73, hp_q_30203, by norm_num⟩
  by_cases h30211 : p = 30211
  · subst h30211; exact ⟨(192 : ℤ), 6653, hp_q_30211, by norm_num⟩
  by_cases h30223 : p = 30223
  · subst h30223; exact ⟨(174 : ℤ), 53, hp_q_30223, by norm_num⟩
  by_cases h30259 : p = 30259
  · subst h30259; exact ⟨(174 : ℤ), 17, hp_q_30259, by norm_num⟩
  by_cases h30271 : p = 30271
  · subst h30271; exact ⟨(174 : ℤ), 5, hp_q_30271, by norm_num⟩
  exfalso; simp_all
