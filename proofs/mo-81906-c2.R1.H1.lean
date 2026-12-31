import OMAReductions.R_mo_81906_c2_R1

open OMA.S_mo_81906_c2

theorem OMA.solution : OMA.R_mo_81906_c2_R1.H1 := by
  intro r γ p
  constructor
  · rintro ⟨x, _, hzero⟩
    have heq : (fun i : Fin 0 => (x i : ℂ)) = (fun _ : Fin 0 => (1 : ℂ)) :=
      funext fun i => Fin.elim0 i
    rwa [heq] at hzero
  · intro hzero
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by
      have heq : (fun i : Fin 0 => ((Fin.elim0 i : ℂˣ) : ℂ)) = (fun _ : Fin 0 => (1 : ℂ)) :=
        funext fun i => Fin.elim0 i
      rwa [heq]⟩
