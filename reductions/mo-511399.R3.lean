import OMAStatements.S_mo_511399

-- Reduction mo-511399.R3 of How often can $(an+1)(bn+1)(cn+1)$ be a square?
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_511399_R3

/- Factor the squarefree parts of the first two entries. The third
   squarefree part must then be their symmetric difference. -/
lemma square_triad (u v w : ℕ) (hu : 0 < u) (hv : 0 < v)
    (h : IsSquare (u*v*w)) :
    ∃ d e f i j k : ℕ, Squarefree (d*e) ∧ Squarefree (d*f) ∧ Squarefree (e*f) ∧
      u=d*e*i^2 ∧ v=d*f*j^2 ∧ w=e*f*k^2 := by
  obtain ⟨r,i,hi,hr⟩ := Nat.sq_mul_squarefree u
  obtain ⟨s,j,hj,hs⟩ := Nat.sq_mul_squarefree v
  let d := Nat.gcd r s
  let e := r / d
  let f := s / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hr.ne_zero)
  have he : d * e = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r s)
  have hf : d * f = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right r s)
  have hde : Squarefree (d*e) := he.symm ▸ hr
  have hdf : Squarefree (d*f) := hf.symm ▸ hs
  have hef : Squarefree (e*f) :=
    (Nat.squarefree_mul (Nat.coprime_div_gcd_div_gcd hd)).mpr
      ⟨(Nat.squarefree_mul_iff.mp hde).2.2, (Nat.squarefree_mul_iff.mp hdf).2.2⟩
  have h₁ : u = d*e*i^2 := by rw [he, mul_comm, hi]
  have h₂ : v = d*f*j^2 := by rw [hf, mul_comm, hj]
  have hi0 : 0 < i := Nat.pos_of_ne_zero (by intro ha; simp [ha] at hi; omega)
  have hj0 : 0 < j := Nat.pos_of_ne_zero (by intro ha; simp [ha] at hj; omega)
  have he0 := Nat.pos_of_ne_zero hef.ne_zero
  obtain ⟨y,hy⟩ := h
  have eq : y^2 = (d*i*j)^2 * (e*f*w) := by
    rw [sq, ← hy, h₁, h₂]
    ring
  have hdiv : d*i*j ∣ y := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨_,eq⟩
  obtain ⟨z,hz⟩ := hdiv
  rw [hz, mul_pow] at eq
  have eq' := Nat.mul_left_cancel (by positivity : 0 < (d*i*j)^2) eq
  have hh : e*f ∣ z := (hef.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp ⟨_,eq'⟩
  obtain ⟨k,hk⟩ := hh
  refine ⟨d,e,f,i,j,k,hde,hdf,hef,h₁,h₂, Nat.mul_left_cancel he0 ?_⟩
  rw [← eq', hk]
  ring

lemma common_gap {a b x d : ℕ} (ha : d ∣ a*x+1) (hb : d ∣ b*x+1) :
    d ∣ b-a := by
  have h := Nat.dvd_sub (dvd_mul_of_dvd_right ha b) (dvd_mul_of_dvd_right hb a)
  rwa [show b*(a*x+1) - a*(b*x+1) = b-a by
    rw [show b*(a*x+1) = a*b*x+b by ring, show a*(b*x+1) = a*b*x+a by ring,
      Nat.add_sub_add_left]] at h

/- Each branch has three squarefree edge labels, supported on the
   coefficient differences. There is no bound on the three roots. -/
lemma classify (a b c x : ℕ) (h : IsSquare ((a*x+1)*(b*x+1)*(c*x+1))) :
    ∃ d e f i j k : ℕ, d ∣ b-a ∧ e ∣ c-a ∧ f ∣ c-b ∧
       Squarefree (d*e) ∧ Squarefree (d*f) ∧ Squarefree (e*f) ∧
       a*x+1 = d*e*i^2 ∧ b*(d*e*i^2)+a = a*(d*f*j^2)+b ∧
       c*(d*e*i^2)+a = a*(e*f*k^2)+c := by
  obtain ⟨d,e,f,i,j,k,hd,he,hf,h₁,h₂,h₃⟩ := square_triad _ _ _ (by omega) (by omega) h
  have da : d ∣ a*x+1 := ⟨e*i^2, by rw [h₁, mul_assoc]⟩
  have db : d ∣ b*x+1 := ⟨f*j^2, by rw [h₂, mul_assoc]⟩
  have ea : e ∣ a*x+1 := ⟨d*i^2, by rw [h₁]; ring⟩
  have ec : e ∣ c*x+1 := ⟨f*k^2, by rw [h₃, mul_assoc]⟩
  have fb : f ∣ b*x+1 := ⟨d*j^2, by rw [h₂]; ring⟩
  have fc : f ∣ c*x+1 := ⟨e*k^2, by rw [h₃]; ring⟩
  refine ⟨d,e,f,i,j,k,common_gap da db,common_gap ea ec,common_gap fb fc,
    hd,he,hf,h₁,?_,?_⟩
  · rw [← h₁, ← h₂]
    ring
  · rw [← h₁, ← h₃]
    ring

/- A primitive integral direction eliminates all congruence tests on
   the parameter in the intersection of the two quadrics. -/
def H1 : Prop :=
  ∀ a b c U V W : ℕ, 0 < a → Nat.Coprime a (Nat.gcd b c) →
    1 < U → b*U+a = a*V+b → c*U+a = a*W+c →
    ∃ x : ℕ, 0 < x ∧ U = a*x+1 ∧ V = b*x+1 ∧ W = c*x+1

/- Look for six distinct first coordinates on the union of the branches.
   The three divisor choices are finite at fixed a,b,c. The roots i,j,k
   are unbounded and branches need not be distinct. The lemma classify
   shows how to obtain these equations from any hit. -/
def H2 : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ Nat.Coprime a (Nat.gcd b c) ∧
    ∃ U : Fin 6 → ℕ, Function.Injective U ∧ ∀ t,
      1 < U t ∧ ∃ d e f i j k : ℕ, d ∣ b-a ∧ e ∣ c-a ∧ f ∣ c-b ∧
        Squarefree (d*e) ∧ Squarefree (d*f) ∧ Squarefree (e*f) ∧
        U t = d*e*i^2 ∧ b*(U t)+a = a*(d*f*j^2)+b ∧
        c*(U t)+a = a*(e*f*k^2)+c

theorem main : H1 → H2 → type_of% @OMA.S_mo_511399.main := by
  rintro h₁ ⟨a,b,c,ha,hab,hbc,hp,U,hU,hs⟩
  have solve (t : Fin 6) : ∃ x : ℕ, 0 < x ∧ U t = a*x+1 ∧
      IsSquare ((a*x+1)*(b*x+1)*(c*x+1)) := by
    obtain ⟨ht,d,e,f,i,j,k,_,_,_,_,_,_,hu,hv,hw⟩ := hs t
    obtain ⟨x,hx,hax,hbx,hcx⟩ := h₁ a b c _ _ _ ha hp ht hv hw
    refine ⟨x,hx,hax,d*e*f*i*j*k,?_⟩
    rw [← hax, ← hbx, ← hcx, hu]
    ring
  choose x hx hux hsx using solve
  have hinj : Function.Injective x := by
    intro s t h
    apply hU
    rw [hux, hux, h]
  refine ⟨![a,b,c], ?_, ?_, ?_⟩
  · intro u v huv
    fin_cases u <;> fin_cases v <;> simp at huv ⊢ <;> omega
  · intro i
    fin_cases i <;> simp <;> omega
  · have hl : 6 ≤ (Set.range x).encard := by
      simpa using hinj.encard_range
    apply le_trans hl
    apply Set.encard_mono
    rintro _ ⟨t,rfl⟩
    exact ⟨hx t, by rw [Fin.prod_univ_three]; exact hsx t⟩

end OMA.R_mo_511399_R3
