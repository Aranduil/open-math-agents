import OMAStatements.S_mo_101248_c2

section

open TensorProduct OMA.S_mo_101248_c2
open scoped Coalgebra

namespace OMA.P_mo_101248_c2

universe u

theorem map_extend {K S R R' : Type u} [CommRing K] [CommRing S] [Algebra K S] [CommRing R]
    [Algebra K R] [CommRing R'] [Algebra K R'] (f : R →ₐ[K] R') (J : Ideal S) : extend (K := K) R J ≤
      (extend (K := K) R' J).comap (Algebra.TensorProduct.map (AlgHom.id K S) f) :=
  Ideal.map_le_of_le_comap fun s hs => by
    show s ⊗ₜ f 1 ∈ extend (K := K) R' J
    rw [map_one]
    exact Ideal.mem_map_of_mem _ hs

variable (K A B : Type u) [CommRing K] [CommRing A] [Algebra K A] [CommRing B] [HopfAlgebra K B]

noncomputable def cofreeEta : A ⊗[K] B →ₐ[K] (A ⊗[K] B) ⊗[K] B :=
  (Algebra.TensorProduct.assoc K K K A B B).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K A) (Bialgebra.comulAlgHom K B))

theorem eta_tmul (a : A) (b : B) : cofreeEta K A B (a ⊗ₜ b) =
    ∑ i ∈ (ℛ K b).index, (a ⊗ₜ (ℛ K b).left i) ⊗ₜ (ℛ K b).right i := by
  simp [cofreeEta, ← (ℛ K b).eq, tmul_sum]

theorem dense_of (h : ∀ (H : SplitHopfAlgebroid K (A ⊗[K] B) B) (J : Ideal (A ⊗[K] B)),
      Invariant H J → RightUnitCondition H J) (z : A ⊗[K] B)
    (hz : ∀ α : B →ₐ[K] K, Algebra.TensorProduct.map (AlgHom.id K A) α z = 0) : z = 0 := by
  let J : Ideal (A ⊗[K] B) := ⨅ α : B →ₐ[K] K,
    RingHom.ker (Algebra.TensorProduct.map (AlgHom.id K A) α)
  have hJ w : w ∈ J ↔ ∀ α : B →ₐ[K] K, Algebra.TensorProduct.map (AlgHom.id K A) α w = 0 := by
    simp [J]
  have h1 := h ⟨cofreeEta K A B, fun z => by
      induction z with
      | tmul a b =>
        have := congr((Algebra.TensorProduct.assoc K K K A B (B ⊗[K] B)).symm (a ⊗ₜ
          $(Coalgebra.sum_tmul_tmul_eq (ℛ K b) (fun _ => ℛ K _) fun _ => ℛ K _)))
        simpa [eta_tmul, sum_tmul, tmul_sum, ← (ℛ K _).eq] using this
      | _ => simp_all,
    fun z => by
      induction z with
      | tmul a b =>
        have := congr(a ⊗ₜ[K] TensorProduct.rid K B $(Coalgebra.sum_tmul_counit_eq (ℛ K b)))
        simp only [map_sum, TensorProduct.rid_tmul, tmul_sum, tmul_smul, one_smul] at this
        simpa [eta_tmul] using this
      | _ => simp_all⟩ J (fun α w hw => (hJ _).2 fun β => by
    rw [← (hJ w).1 hw (WithConv.toConv β * WithConv.toConv α).ofConv]
    clear hw
    induction w with
    | tmul a b =>
      simp [act, eta_tmul, AlgHom.convMul_def, ← (ℛ K b).eq, tmul_sum, ← tmul_smul, mul_comm]
    | _ => simp_all) z ((hJ z).2 hz)
  let q := (Algebra.TensorProduct.rid K K A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K A) (Bialgebra.counitAlgHom K B))
  have e w : Algebra.TensorProduct.map q (AlgHom.id K B) (cofreeEta K A B w) = w := by
    induction w with
    | tmul a b =>
      simpa [q, eta_tmul, tmul_sum, ← smul_tmul'] using
        congr(a ⊗ₜ[K] $(Coalgebra.sum_counit_smul (ℛ K b)))
    | _ => simp_all
  exact (e z).symm.trans (Ideal.map_le_of_le_comap
    (K := RingHom.ker (Algebra.TensorProduct.map q (AlgHom.id K B)))
    (fun w hw => by simp [q, (hJ w).1 hw (Bialgebra.counitAlgHom K B)]) h1)

end OMA.P_mo_101248_c2

theorem OMA.solution : type_of% @OMA.S_mo_101248_c2.main := by
  refine ⟨fun K S B _ _ _ _ _ H => ?_, fun K S B _ _ _ _ _ H J => ?_,
    fun K B _ _ _ => ⟨fun h A _ _ => OMA.P_mo_101248_c2.dense_of K A B fun H J => (h _ H J).1,
      fun h S _ _ H J => ?_⟩, fun h => ?_⟩
  · refine ⟨(AlgEquiv.algHomUnitsEquiv K S).toMonoidHom.comp (MonoidHom.toHomUnits
      ⟨⟨fun α => act H α.ofConv, AlgHom.ext H.counit⟩, fun α β => AlgHom.ext fun s => ?_⟩),
      fun α s => rfl, fun x α s => ?_⟩
    · let Φ := (Algebra.TensorProduct.rid K K S).toAlgHom.comp (Algebra.TensorProduct.map
        (AlgHom.id K S) ((Algebra.TensorProduct.lmul' K).comp
          (Algebra.TensorProduct.map α.ofConv β.ofConv)))
      have h2 (t : S ⊗[K] B) : Φ (Algebra.TensorProduct.assoc K K K S B B
          (Algebra.TensorProduct.map H.etaR (AlgHom.id K B) t)) = act H α.ofConv
          (Algebra.TensorProduct.rid K K S (Algebra.TensorProduct.map (AlgHom.id K S) β.ofConv t)) := by
        induction t with
        | tmul x y =>
          simp [act]
          induction H.etaR x <;> simp_all [Φ, add_tmul, smul_smul, mul_comm]
        | _ => simp_all
      change act H (α * β).ofConv s = act H α.ofConv (act H β.ofConv s)
      refine Eq.trans ?_ ((congrArg Φ (H.coassoc s)).symm.trans (h2 _))
      simp [Φ, act, AlgHom.convMul_def, Algebra.TensorProduct.map_id_comp]
    · change x (act H α s) = _
      simp only [act, AlgHom.comp_apply]
      induction H.etaR s <;> simp_all [mul_comm]
  · refine ⟨fun h s hs => ?_, fun h R _ _ α => ?_⟩
    · simpa [actBase, ← Algebra.TensorProduct.one_def] using
        h B (.id K B) (s ⊗ₜ 1) (Ideal.mem_map_of_mem Algebra.TensorProduct.includeLeft hs)
    · refine fun z hz => Ideal.map_le_of_le_comap (K := .comap (actBase H R α) (extend R J)) (fun s hs => ?_) hz
      simpa [actBase, ← Algebra.TensorProduct.one_def] using
        OMA.P_mo_101248_c2.map_extend α J (h s hs)
  · refine ⟨fun hI s hs => ?_, fun hR α s hs => Ideal.map_le_of_le_comap
      (K := J.comap (Algebra.TensorProduct.rid K K S)) (fun s hs => by simpa)
      (OMA.P_mo_101248_c2.map_extend α J (hR s hs))⟩
    refine Ideal.map_mono (Ideal.Quotient.mkₐ_ker K J).le
      ((Algebra.TensorProduct.rTensor_ker (R := K) (C := B) _
        (Ideal.Quotient.mkₐ_surjective K J)).le (RingHom.mem_ker.2 (h (S ⧸ J) _ fun α =>
          (Algebra.TensorProduct.rid K K (S ⧸ J)).injective ?_)))
    have e (t : S ⊗[K] B) : Algebra.TensorProduct.rid K K (S ⧸ J)
        (Algebra.TensorProduct.map (AlgHom.id K _) α
          (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K J) (AlgHom.id K B) t)) =
        Ideal.Quotient.mkₐ K J (Algebra.TensorProduct.rid K K S
          (Algebra.TensorProduct.map (AlgHom.id K S) α t)) := by
      induction t <;> simp_all
    rw [map_zero, e]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI α s hs)
  · have h1 := OMA.P_mo_101248_c2.dense_of (ZMod 2) (ZMod 2) (LaurentPolynomial (ZMod 2))
      (fun H J => (h _ _ _ H J).1) (1 ⊗ₜ (LaurentPolynomial.T 1 - 1)) fun α => by
        simp [(by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _
          ((LaurentPolynomial.isUnit_T 1).map α).ne_zero]
    have h2 := congrArg (Algebra.TensorProduct.lid (ZMod 2) (LaurentPolynomial (ZMod 2))) h1
    simp [sub_eq_zero] at h2
    simpa [← LaurentPolynomial.T_zero] using congrArg LaurentPolynomial.degree h2

end
