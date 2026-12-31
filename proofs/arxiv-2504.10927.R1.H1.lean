-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2504_10927_R1

noncomputable section

open FirstOrder FirstOrder.Language FirstOrder.Ring Polynomial IsLocalRing

namespace OMA.Proof_arxiv_2504_10927_R1_H1

/-- Adically complete local rings and local rings with nil maximal ideal are Henselian. -/
private lemma henselian_of_complete_or_nil (R : Type*) [CommRing R] [IsLocalRing R]
    (h : IsAdicComplete (maximalIdeal R) R ∨ ∀ x ∈ maximalIdeal R, IsNilpotent x) :
    HenselianLocalRing R where
  is_henselian f hf a₀ h₁ h₂ := by
    obtain h | h := h
    · exact HenselianRing.is_henselian (I := maximalIdeal R) f hf a₀ h₁ (h₂.map _)
    · obtain ⟨r, ⟨hr, h0⟩, -⟩ := f.existsUnique_nilpotent_sub_and_aeval_eq_zero (h _ h₁) h₂
      exact ⟨r, h0, by simpa using neg_mem (nilradical_le_prime (maximalIdeal R) hr)⟩

/-- The monic polynomial of degree `n` with lower coefficients `c`. -/
private def monicPoly {T : Type*} [CommRing T] {n : ℕ} (c : Fin n → T) : T[X] :=
  X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

private def isUnitFormula {k : ℕ} (t : Language.ring.Term (Empty ⊕ Fin k)) :
    Language.ring.BoundedFormula Empty k :=
  ∃' ((t.relabel (Sum.map id Fin.castSucc) * &(Fin.last k)) =' 1)

private lemma realize_isUnitFormula {T : Type*} [CommRing T] [CompatibleRing T] {k : ℕ}
    (t : Language.ring.Term (Empty ⊕ Fin k)) (xs : Fin k → T) :
    (isUnitFormula t).Realize default xs ↔ IsUnit (t.realize (Sum.elim default xs)) := by
  simp [isUnitFormula, Sum.elim_comp_map, isUnit_iff_exists_inv]

/-- Hensel's lemma for monic polynomials of degree `n`, as a first-order sentence. -/
private def henselSentence (n : ℕ) : Language.ring.Sentence :=
  let P := monicPoly fun i : Fin n => FreeCommRing.of (Sum.inr i.castSucc : Empty ⊕ Fin (n + 1))
  let Q := monicPoly fun i : Fin n =>
    FreeCommRing.of (Sum.inr i.castSucc.castSucc : Empty ⊕ Fin (n + 2))
  let a := FreeCommRing.of (Sum.inr (Fin.last n))
  (∼(isUnitFormula (termOfFreeCommRing (P.eval a))) ⟹
    isUnitFormula (termOfFreeCommRing (P.derivative.eval a)) ⟹
    ∃' (termOfFreeCommRing (Q.eval (FreeCommRing.of (Sum.inr (Fin.last (n + 1))))) =' 0 ⊓
      ∼(isUnitFormula (&(Fin.last (n + 1)) + -&(Fin.last n).castSucc)))).alls

private lemma realize_henselSentence {T : Type*} [CommRing T] [IsLocalRing T] [CompatibleRing T]
    (n : ℕ) : T ⊨ henselSentence n ↔
      ∀ (a : T) (c : Fin n → T), (monicPoly c).eval a ∈ maximalIdeal T →
        IsUnit ((monicPoly c).derivative.eval a) →
        ∃ b, (monicPoly c).IsRoot b ∧ b - a ∈ maximalIdeal T := by
  simp only [Sentence.Realize, henselSentence, BoundedFormula.realize_alls]
  refine (Fin.snocEquiv _).surjective.forall.trans
    (Prod.forall.trans (forall₂_congr fun a c => ?_))
  simp [realize_isUnitFormula, realize_termOfFreeCommRing, monicPoly, eval_finsetSum,
    derivative_X_pow, Fin.snocEquiv, ← sub_eq_add_neg]

end OMA.Proof_arxiv_2504_10927_R1_H1

open OMA.Proof_arxiv_2504_10927_R1_H1

theorem OMA.solution : OMA.R_arxiv_2504_10927_R1.H1 := by
  intro R _ _ hnip hcase
  let _ := compatibleRingOfRing R
  have shatter : ∀ φ : Language.ring.Formula (Fin 1 ⊕ Fin 1),
      (∀ n : ℕ, ∃ (a : Fin n → R) (b : Finset (Fin n) → R),
        ∀ i S, φ.Realize (Sum.elim (fun _ => a i) fun _ => b S) ↔ i ∈ S) → False :=
    fun φ h => hnip 1 1 φ fun n =>
      let ⟨a, b, hab⟩ := h n
      ⟨fun i _ => a i, fun S _ => b S, hab⟩
  rcases hcase with h | h | ⟨S, _, _, hS, heq⟩ | h | h
  · exact henselian_of_complete_or_nil R (.inl h)
  · exact henselian_of_complete_or_nil R (.inr h)
  · let _ := compatibleRingOfRing S
    have := henselian_of_complete_or_nil S hS
    refine { is_henselian := fun f hf a₀ h₁ h₂ => ?_ }
    have H := (realize_henselSentence _).1
      ((heq.realize_sentence (henselSentence f.natDegree)).2
        ((realize_henselSentence _).2 fun a c => HenselianLocalRing.is_henselian _
          (monic_X_pow_add (degree_sum_fin_lt c)) a)) a₀ fun i => f.coeff i
    have e : monicPoly (fun i : Fin f.natDegree => f.coeff i) = f := by
      rw [monicPoly, Fin.sum_univ_eq_sum_range fun i => C (f.coeff i) * X ^ i]
      exact hf.as_sum.symm
    rw [e] at H
    exact H h₁ h₂
  · refine (shatter (∃' (Term.var (Sum.inl (Sum.inr 0)) =' (Term.var (Sum.inl (Sum.inl 0)) * &0)))
      ?_).elim
    simpa [Formula.Realize, Fin.snoc, dvd_def] using h
  · refine (shatter (∃' ((Term.var (Sum.inl (Sum.inl 0)) + Term.var (Sum.inl (Sum.inr 0))) ='
      (&0 * &0))) ?_).elim
    simpa [Formula.Realize, Fin.snoc, IsSquare] using h

end
