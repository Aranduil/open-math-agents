import OMAStatements.S_mo_292826

open OMA.S_mo_292826 Real

-- A global example. The conformal factor is cosh(x+y), and H only depends on x.
private noncomputable def F (p : P) : V :=
  ![-cosh (p.1+p.2),sinh (p.1+p.2) - p.1*cosh (p.1+p.2),-p.1^2/2,p.1]

private lemma xx (p : P) : fx F p =
    ![-sinh (p.1+p.2),-p.1*sinh (p.1+p.2),-p.1,1] := by
  ext i; fin_cases i <;> simp (disch := fun_prop)
    [fx,X,F,deriv_fun_sub,deriv_fun_mul,deriv_fun_pow] <;> ring

private lemma yy (p : P) : fy F p =
    ![-sinh (p.1+p.2),cosh (p.1+p.2)-p.1*sinh (p.1+p.2),0,0] := by
  ext i; fin_cases i <;> simp (disch := fun_prop)
    [fy,Y,F,deriv_fun_sub,deriv_fun_mul] <;> ring

private lemma mm (p : P) : m F p = cosh (p.1+p.2) := by
  simp [m,xx,yy,pair]

private lemma hh (p : P) : H F p = ![-1,-p.1,0,0] := by
  ext i
  change X (fun q => fy F q i) p / m F p = _
  simp only [yy,mm]
  have hn := (cosh_pos (p.1+p.2)).ne'
  fin_cases i <;> simp (disch := fun_prop)
    [X,deriv_fun_sub,deriv_fun_mul] <;> field_simp <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292826.main) := by
  intro h
  have hc : ContDiff ℝ ⊤ F := by
    apply contDiff_pi.mpr; intro i; fin_cases i <;> simp [F] <;> fun_prop
  have bad := h Set.univ F isOpen_univ hc.contDiffOn (by
    intro p _
    rw [xx,yy,mm]
    refine ⟨?_,?_,(cosh_pos _).ne'⟩ <;> simp [pair] <;> ring) (by
    intro p _; rw [hh]; constructor
    · intro he; simpa using congrFun he 0
    · simp [pair]) (by intro p _ i; simp [X,Y,hh]) (0,0) trivial
  simp (disch := fun_prop) [mm,X,Y] at bad
