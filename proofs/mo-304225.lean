import OMAStatements.S_mo_304225

open OMA.S_mo_304225

namespace OMA.P_mo_304225

def A : Fin 3 → Fin 6 → Pt
  | 1, 0 => (6, 0)
  | 1, 1 => (0, 8)
  | 1, 2 => (-6, 0)
  | _, _ => (0, 0)

def C : Fin 3 → Circ
  | 0 => (3, 0, 3)
  | 1 => (0, 4, 4)
  | 2 => (-3, 0, 3)

end OMA.P_mo_304225

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304225.main) := by
  intro h
  have h1 : ∀ i j, On (OMA.P_mo_304225.C ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩) (OMA.P_mo_304225.A i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [On, OMA.P_mo_304225.C, OMA.P_mo_304225.A] <;> norm_num
  have h2 : ∃ c, ∀ j, On c (OMA.P_mo_304225.A 0 j) := by
    refine ⟨(0, 0, 0), ?_⟩
    intro j
    fin_cases j <;> simp [On, OMA.P_mo_304225.A]
  have h3 : ∀ i j, Face OMA.P_mo_304225.A i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨(3, 4, 5), by simp [On, OMA.P_mo_304225.A]; norm_num,
        by simp [On, OMA.P_mo_304225.A]; norm_num,
        by simp [On, OMA.P_mo_304225.A]; norm_num,
        by simp [On, OMA.P_mo_304225.A]; norm_num⟩
    · exact ⟨(-3, 4, 5), by simp [On, OMA.P_mo_304225.A]; norm_num,
        by simp [On, OMA.P_mo_304225.A]; norm_num,
        by simp [On, OMA.P_mo_304225.A]; norm_num,
        by simp [On, OMA.P_mo_304225.A]; norm_num⟩
    · exact ⟨(-3, 0, 3), by simp [On, OMA.P_mo_304225.A] <;> norm_num,
        by simp [On, OMA.P_mo_304225.A] <;> norm_num,
        by simp [On, OMA.P_mo_304225.A] <;> norm_num,
        by simp [On, OMA.P_mo_304225.A] <;> norm_num⟩
    · exact ⟨(0, 0, 0), by simp [On, OMA.P_mo_304225.A],
        by simp [On, OMA.P_mo_304225.A],
        by simp [On, OMA.P_mo_304225.A],
        by simp [On, OMA.P_mo_304225.A]⟩
    · exact ⟨(0, 0, 0), by simp [On, OMA.P_mo_304225.A],
        by simp [On, OMA.P_mo_304225.A],
        by simp [On, OMA.P_mo_304225.A],
        by simp [On, OMA.P_mo_304225.A]⟩
    · exact ⟨(3, 4, 5), by simp [On, OMA.P_mo_304225.A]; norm_num,
        by simp [On, OMA.P_mo_304225.A]; norm_num,
        by simp [On, OMA.P_mo_304225.A]; norm_num,
        by simp [On, OMA.P_mo_304225.A]; norm_num⟩
    · exact ⟨(-3, 4, 5), by simp [On, OMA.P_mo_304225.A]; norm_num,
        by simp [On, OMA.P_mo_304225.A]; norm_num,
        by simp [On, OMA.P_mo_304225.A]; norm_num,
        by simp [On, OMA.P_mo_304225.A]; norm_num⟩
    · exact ⟨(-3, 0, 3), by simp [On, OMA.P_mo_304225.A] <;> norm_num,
        by simp [On, OMA.P_mo_304225.A] <;> norm_num,
        by simp [On, OMA.P_mo_304225.A] <;> norm_num,
        by simp [On, OMA.P_mo_304225.A] <;> norm_num⟩
    · exact ⟨(0, 0, 0), by simp [On, OMA.P_mo_304225.A],
        by simp [On, OMA.P_mo_304225.A],
        by simp [On, OMA.P_mo_304225.A],
        by simp [On, OMA.P_mo_304225.A]⟩
    · exact ⟨(0, 0, 0), by simp [On, OMA.P_mo_304225.A],
        by simp [On, OMA.P_mo_304225.A],
        by simp [On, OMA.P_mo_304225.A],
        by simp [On, OMA.P_mo_304225.A]⟩
  obtain ⟨_, c, hc⟩ := h 2 OMA.P_mo_304225.A OMA.P_mo_304225.C h1 h2 h3 1
  have p0 : On c (6, 0) := hc 0
  have p2 : On c (-6, 0) := hc 2
  have p3 : On c (0, 0) := hc 3
  simp only [On] at p0 p2 p3
  nlinarith
