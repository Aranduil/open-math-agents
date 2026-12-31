import OMAReductions.R_wp_nakai_conjecture_R2

/-! Differential operators under transfer and the powers of stable ideals. -/
-- Credit: @kumagi
namespace OMA.R_wp_nakai_conjecture_R2_H1_R2
open OMA.S_wp_nakai_conjecture

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]


theorem stable_power (I : Ideal A) (d : Derivation ℂ A A)
    (h : ∀ x ∈ I, d x ∈ I) (m : ℕ) : ∀ x ∈ I^m, d x ∈ I^m := by
  induction m with
  | zero => simp [Ideal.one_eq_top]
  | succ m ih =>
    rw [pow_succ]
    intro x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [d.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
      exact add_mem (Ideal.mul_mem_mul ha (h b hb)) (Ideal.mul_mem_mul (ih a ha) hb)
    · intro a b ha hb
      rw [map_add]
      exact add_mem ha hb

theorem stable_words (I : Ideal A) (h : ∀ d : Derivation ℂ A A, ∀ x ∈ I, d x ∈ I)
    (m : ℕ) (D : Module.End ℂ A) (hD : D ∈ generatedByDerivations A) :
    ∀ x ∈ I^m, D x ∈ I^m := by
  unfold generatedByDerivations at hD
  induction hD using Algebra.adjoin_induction with
  | mem E he =>
    rcases he with ⟨a,rfl⟩ | ⟨d,rfl⟩
    · exact fun _ hx => (I^m).mul_mem_left a hx
    · exact stable_power I d (h d) m
  | algebraMap r =>
    intro x hx
    change r • x ∈ I^m
    rw [Algebra.smul_def]
    exact (I^m).mul_mem_left _ hx
  | add E F _ _ he hf => exact fun x hx => add_mem (he x hx) (hf x hx)
  | mul E F _ _ he hf => exact fun x hx => he _ (hf x hx)

/-- Pull an operator back without increasing its order. No assumption
on the order of g as a differential operator is needed. -/
theorem transfer (f : A →ₐ[ℂ] B) (g : B →ₗ[ℂ] A)
    (hg : ∀ a b, g (f a * b) = a * g b)
    {n : ℕ} {D : Module.End ℂ B} (hD : HasOrderAtMost n D) :
    HasOrderAtMost n (g.comp (D.comp f.toLinearMap)) := by
  induction n generalizing D with
  | zero =>
    obtain ⟨b,rfl⟩ := hD
    refine ⟨g b,?_⟩
    ext x
    change g (b * f x) = g b * x
    rw [mul_comm b,hg,mul_comm]
  | succ n ih =>
    intro a
    have h := ih (hD (f a))
    convert h using 1
    ext x
    change g (D (f (a*x))) - a * g (D (f x)) =
      g (D (f a * f x) - f a * D (f x))
    rw [map_mul,map_sub,hg]

omit [Algebra ℂ A] in
/-- A plateau in the powers of an ideal already forces idempotence.
Reducedness lets us descend the annihilation from powers to elements. -/
theorem strict_powers [IsReduced A] [IsNoetherianRing A] (I : Ideal A) (hi : I*I ≠ I) :
    StrictAnti (fun m : ℕ => I^m) := by
  apply strictAnti_nat_of_succ_lt
  intro m
  refine lt_of_le_not_ge (Ideal.pow_le_pow_right (by omega)) ?_
  intro h
  have hm : I^m ≤ I • (I^m : Ideal A) := by
    change I^m ≤ I * I^m
    rwa [← pow_succ']
  obtain ⟨r,hr,ha⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I (I^m) (IsNoetherian.noetherian _) hm
  apply hi
  refine le_antisymm Ideal.mul_le_right ?_
  intro x hx
  have hv : r*x^m = 0 := ha _ (Ideal.pow_mem_pow hx m)
  have hz : r*x = 0 := by
    apply IsNilpotent.eq_zero
    refine ⟨m+1,?_⟩
    rw [mul_pow,pow_succ r,pow_succ x]
    linear_combination (r^m*x) * hv
  have he : (r-1)*x ∈ I*I := Ideal.mul_mem_mul hr hx
  simpa [sub_mul,hz] using he

/-- A conductor multiplier c yields a linear transfer g with f(g b)=f(c)b. -/
theorem conductor (f : A →ₐ[ℂ] B) (hf : Function.Injective f) (c : A)
    (hc : ∀ b, ∃ a, f a = f c * b) :
    ∃ g : B →ₗ[ℂ] A, (∀ a b, g (f a * b) = a * g b) ∧ g 1 = c ∧
      ∀ b, f (g b) = f c * b := by
  choose u hu using hc
  let g : B →ₗ[ℂ] A :=
    { toFun := u
      map_add' := fun x y => hf (by rw [hu,map_add,hu,hu,mul_add])
      map_smul' := fun z x => hf (by
        change f (u (z • x)) = f (z • u x)
        rw [hu,map_smul,hu,mul_smul_comm]) }
  refine ⟨g,?_,?_,hu⟩
  · intro a b
    apply hf
    change f (u (f a * b)) = f (a * u b)
    rw [hu,map_mul,hu,mul_left_comm]
  · apply hf
    change f (u 1) = f c
    rw [hu,mul_one]

theorem power_transfer (I : Ideal A)
    (hi : ∀ d : Derivation ℂ A A, ∀ x ∈ I, d x ∈ I)
    (h : ∀ n D, HasOrderAtMost n D → D ∈ generatedByDerivations A)
    (f : A →ₐ[ℂ] B) (g : B →ₗ[ℂ] A) (hg : ∀ a b, g (f a * b) = a * g b)
    (m n : ℕ) (D : Module.End ℂ B) (hd : HasOrderAtMost n D) (x : A) (hx : x ∈ I^m) :
    g (D (f x)) ∈ I^m :=
  stable_words I hi m _ (h n _ (transfer f g hg hd)) x hx

/-- In a generated algebra every conductor multiplier must lie in each
power from which an operator on the extension can extract one. -/
theorem extract (I : Ideal A) (hi : ∀ d : Derivation ℂ A A, ∀ x ∈ I, d x ∈ I)
    (h : ∀ n D, HasOrderAtMost n D → D ∈ generatedByDerivations A)
    (f : A →ₐ[ℂ] B) (hf : Function.Injective f) (c : A)
    (hc : ∀ b, ∃ a, f a = f c * b)
    {m n : ℕ} {x : A} (hx : x ∈ I^m)
    {D : Module.End ℂ B} (hd : HasOrderAtMost n D) (he : D (f x) = 1) : c ∈ I^m := by
  obtain ⟨g,hg,hgc,_⟩ := conductor f hf c hc
  have hm := power_transfer I hi h f g hg m n D hd x hx
  rwa [he,hgc] at hm

/-- A surjective map has a transfer for every multiplier annihilating its kernel. -/
theorem descend (f : A →ₐ[ℂ] B) (hf : Function.Surjective f) (c : A)
    (hc : ∀ x, f x = 0 → c * x = 0) :
    ∃ g : B →ₗ[ℂ] A, (∀ a b, g (f a * b) = a * g b) ∧ g 1 = c := by
  choose u hu using (show ∀ b, ∃ a, f a = b from hf)
  have hw : ∀ x, c * u (f x) = c*x := by
    intro x
    rw [← sub_eq_zero,← mul_sub]
    exact hc _ (by rw [map_sub,hu,sub_self])
  let g : B →ₗ[ℂ] A :=
    { toFun := fun y => c * u y
      map_add' := by
        intro x y
        obtain ⟨r,rfl⟩ := hf x
        obtain ⟨s,rfl⟩ := hf y
        rw [← map_add,hw,hw,hw,mul_add]
      map_smul' := by
        intro z y
        obtain ⟨s,rfl⟩ := hf y
        change c * u (z • f s) = z • (c * u (f s))
        rw [← map_smul,hw,hw,mul_smul_comm] }
  refine ⟨g,?_,?_⟩
  · intro x y
    obtain ⟨z,rfl⟩ := hf y
    change c * u (f x * f z) = x * (c * u (f z))
    rw [← map_mul,hw,hw,mul_left_comm]
  · change c * u 1 = c
    simpa using hw 1

/-- If the target of a quotient map permits extraction of one from
every nonzero input, the annihilator of its kernel is idempotent. -/
theorem detach [IsReduced A]
    (h : ∀ n D, HasOrderAtMost n D → D ∈ generatedByDerivations A)
    (f : A →ₐ[ℂ] B) (hf : Function.Surjective f)
    (hex : ∀ y : B, y ≠ 0 → ∃ n, ∃ D : Module.End ℂ B, HasOrderAtMost n D ∧ D y = 1)
    (J : Ideal A) (hj : ∀ x, x ∈ J ↔ ∀ y, f y = 0 → x*y = 0) :
    J * J = J := by
  have hs : ∀ d : Derivation ℂ A A, ∀ x ∈ J, d x ∈ J := by
    intro d x hx
    rw [hj]
    intro y hy
    have hz := (hj x).mp hx y hy
    have hd := d.leibniz x y
    rw [hz,map_zero,smul_eq_mul,smul_eq_mul] at hd
    apply IsNilpotent.eq_zero
    refine ⟨2,?_⟩
    linear_combination -(d y * d x) * hz - (d x * y) * hd
  refine le_antisymm Ideal.mul_le_left ?_
  intro c hc
  by_cases h0 : c = 0
  · exact h0.symm ▸ (zero_mem (J*J))
  have hfc : f (c*c) ≠ 0 := fun he => h0 (IsNilpotent.eq_zero
    ⟨3,by rw [pow_succ',sq]; exact (hj c).mp hc _ he⟩)
  obtain ⟨n,D,hd,he⟩ := hex (f (c*c)) hfc
  obtain ⟨g,hg,h1⟩ := descend f hf c ((hj c).mp hc)
  have hx : c*c ∈ J^2 := by rw [sq]; exact Ideal.mul_mem_mul hc hc
  have hy := power_transfer J hs h f g hg 2 n D hd _ hx
  rwa [he,h1,sq] at hy

/-- With a domain quotient and nonzero annihilator, the two ideals
are complementary. The idempotent maps to one on the quotient. -/
theorem complementary [IsReduced A] [IsNoetherianRing A] [IsDomain B]
    (h : ∀ n D, HasOrderAtMost n D → D ∈ generatedByDerivations A)
    (f : A →ₐ[ℂ] B) (hf : Function.Surjective f)
    (hex : ∀ y : B, y ≠ 0 → ∃ n, ∃ D : Module.End ℂ B, HasOrderAtMost n D ∧ D y = 1)
    (J : Ideal A) (hj : ∀ x, x ∈ J ↔ ∀ y, f y = 0 → x*y = 0) (hn : J ≠ ⊥) :
    IsCompl J (RingHom.ker f) := by
  have hi := detach h f hf hex J hj
  obtain ⟨e,he,hje⟩ := (J.isIdempotentElem_iff_of_fg (IsNoetherian.noetherian J)).mp hi
  have hem : e ∈ J := hje.symm ▸ Submodule.mem_span_singleton_self e
  have hfe : f e = 1 := by
    have hfi : IsIdempotentElem (f e) := by rw [IsIdempotentElem, ← map_mul, he.eq]
    apply (IsIdempotentElem.iff_eq_zero_or_one.mp hfi).resolve_left
    intro hz
    have he0 : e = 0 := he.eq.symm.trans ((hj e).mp hem e hz)
    exact hn (by rw [hje,he0,Submodule.span_zero_singleton])
  constructor
  · rw [disjoint_iff,eq_bot_iff]
    intro x hx
    have hh : x ∈ J ∧ f x = 0 := hx
    exact show x = 0 from IsNilpotent.eq_zero
      ⟨2, by rw [sq]; exact (hj _).mp hh.1 x hh.2⟩
  · rw [codisjoint_iff,Ideal.eq_top_iff_one]
    have hker : 1-e ∈ RingHom.ker f := by
      change f (1-e) = 0
      rw [map_sub,map_one,hfe,sub_self]
    simpa using add_mem (show e ∈ J ⊔ RingHom.ker f from Ideal.mem_sup_left hem)
      (Ideal.mem_sup_right hker)

/-- The geometric part, with no operator generation hypothesis. -/
def H1 : Prop := ∀ (A : Type) [CommRing A] [Algebra ℂ A] [IsReduced A] [Algebra.FiniteType ℂ A],
    (∀ I : Ideal A, (∀ d : Derivation ℂ A A, ∀ x ∈ I, d x ∈ I) → I*I = I) →
    Algebra.Smooth ℂ A

/-- Residual obstruction in the presence of a strictly descending
filtration stable under transfers and idempotent annihilators for
kernels of D-simple quotients. -/
def H2 : Prop := ∀ (A : Type) [CommRing A] [Algebra ℂ A] [IsReduced A] [Algebra.FiniteType ℂ A],
    ¬ Algebra.Smooth ℂ A →
    (∀ (B : Type) [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B), Function.Surjective f →
      (∀ y : B, y ≠ 0 → ∃ n, ∃ D : Module.End ℂ B, HasOrderAtMost n D ∧ D y = 1) →
      ∀ J : Ideal A, (∀ x, x ∈ J ↔ ∀ y, f y = 0 → x*y = 0) → J*J = J) →
    ∀ I : Ideal A, (∀ d : Derivation ℂ A A, ∀ x ∈ I, d x ∈ I) →
    StrictAnti (fun m : ℕ => I^m) →
    (∀ (B : Type) [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (g : B →ₗ[ℂ] A),
      (∀ a b, g (f a * b) = a * g b) →
      ∀ m n : ℕ, ∀ D : Module.End ℂ B, HasOrderAtMost n D →
        ∀ x ∈ I^m, g (D (f x)) ∈ I^m) →
    ∃ n, ∃ D : Module.End ℂ A, HasOrderAtMost n D ∧ D ∉ generatedByDerivations A

theorem main : H1 → H2 → OMA.R_wp_nakai_conjecture_R2.H1 := by
  intro h1 h2 A _ _ _ _ _ h
  by_contra hs
  apply hs
  apply h1 A
  intro I hi
  by_contra hne
  let _ := Algebra.FiniteType.isNoetherianRing ℂ A
  obtain ⟨n,D,hd,hbad⟩ := h2 A hs
    (fun _ _ _ f hf hex J hj => detach h f hf hex J hj)
    I hi (strict_powers I hne)
    (fun _ _ _ f g hg => power_transfer I hi h f g hg)
  exact hbad (h _ _ hd)

end OMA.R_wp_nakai_conjecture_R2_H1_R2
