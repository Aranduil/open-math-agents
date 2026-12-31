import OMAStatements.S_arxiv_2309_01594_c2

open OMA.S_arxiv_2309_01594_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_01594_c2.main) := by
  rintro ⟨a, ha⟩
  have h0 := ha (0, 0) (0, 0)
  have h1 := ha (0, 1) (0, 1)
  have h2 := ha (0, 2) (0, 2)
  have h3 := ha (0, 2) (0, 0)
  change a 0 * coefficient (0, 0) (0, 0) 0 + 0 = 1 at h0
  change a 0 * coefficient (0, 1) (0, 1) 0 +
    (a 1 * coefficient (0, 1) (0, 1) 1 + 0) = 1 at h1
  change a 0 * coefficient (0, 2) (0, 2) 0 +
    (a 1 * coefficient (0, 2) (0, 2) 1 +
    (a 2 * coefficient (0, 2) (0, 2) 2 + 0)) = 1 at h2
  change a 0 * coefficient (0, 2) (0, 0) 0 +
    (a 1 * coefficient (0, 2) (0, 0) 1 +
    (a 2 * coefficient (0, 2) (0, 0) 2 + 0)) = 0 at h3
  rw [show coefficient (0, 0) (0, 0) 0 = 2 by decide +kernel] at h0
  rw [show coefficient (0, 1) (0, 1) 0 = 3 by decide +kernel,
    show coefficient (0, 1) (0, 1) 1 = 6 by decide +kernel] at h1
  rw [show coefficient (0, 2) (0, 2) 0 = 4 by decide +kernel,
    show coefficient (0, 2) (0, 2) 1 = 16 by decide +kernel,
    show coefficient (0, 2) (0, 2) 2 = 48 by decide +kernel] at h2
  rw [show coefficient (0, 2) (0, 0) 0 = 1 / 3 by decide +kernel,
    show coefficient (0, 2) (0, 0) 1 = 10 by decide +kernel,
    show coefficient (0, 2) (0, 0) 2 = 48 by decide +kernel] at h3
  linarith
