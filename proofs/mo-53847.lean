import OMAStatements.S_mo_53847

namespace OMA.Aux

open OMA.S_mo_53847

variable {A : Type*} [Fintype A] [DecidableEq A]

def P (g : A → A) (v : A → ℝ) : A → ℝ := fun b =>
  ∑ a ∈ Finset.univ.filter (fun a => g a = b), v a

theorem P_cont (g : A → A) : Continuous (P g) := by
  unfold P; fun_prop

theorem P_single (g : A → A) (a : A) (t : ℝ) :
    P g (Pi.single a t) = Pi.single (g a) t := by
  funext b
  simp only [P, Pi.single_apply]
  rw [Finset.sum_ite_eq']
  simp [eq_comm]

theorem P_zero (g : A → A) : P g 0 = 0 := by
  funext b; simp [P]

theorem mem_star (g : A → A) (v : UnitStar A) : P g v.1 ∈ UnitStar A := by
  obtain ⟨a, t, ht, h⟩ := v.2
  rw [h, P_single]
  exact ⟨_, t, ht, rfl⟩

def PC (g : A → A) : C(UnitStar A, UnitStar A) :=
  ⟨fun v => ⟨P g v.1, mem_star g v⟩,
    ((P_cont g).comp continuous_subtype_val).subtype_mk _⟩

end OMA.Aux

open OMA.Aux OMA.S_mo_53847 in
theorem OMA.solution : type_of% @OMA.S_mo_53847.main := by
  constructor
  · intro T _ _ r V
    rintro ⟨F, hinj, -, -⟩
    have : Nonempty T := ⟨r⟩
    set d := TopologicalSpace.denseSeq T
    have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq T
    let G : C(T, T) → (ℕ → ℝ) := fun f n =>
      dist (f (d (Nat.unpair n).1)) (d (Nat.unpair n).2)
    have hG : Function.Injective G := by
      intro f g hfg
      apply ContinuousMap.ext
      refine congrFun (hd.equalizer f.continuous g.continuous (funext fun i => ?_))
      have e : dist (f (d i)) = dist (g (d i)) := by
        apply hd.equalizer (by fun_prop) (by fun_prop)
        funext j
        simpa [G] using congrFun hfg (Nat.pair i j)
      exact dist_eq_zero.mp (by simp only [Function.comp_apply,e,dist_self])
    exact Function.cantor_injective (G ∘ F) (hG.comp hinj)
  · intro S _ _ _
    have h0 : (0 : WithOne S → ℝ) ∈ UnitStar (WithOne S) :=
      ⟨1, 0, ⟨le_refl _, zero_le_one⟩, by simp⟩
    refine ⟨⟨0, h0⟩, rfl, fun s => PC (fun a => (s : WithOne S) * a), ?_, ?_, ?_⟩
    · intro s s' h
      have := congrArg (fun f : C(UnitStar (WithOne S), UnitStar (WithOne S)) =>
        (f ⟨Pi.single 1 1, 1, 1, ⟨zero_le_one, le_refl _⟩, rfl⟩).1) h
      simp only [PC, ContinuousMap.coe_mk, P_single, mul_one] at this
      have h2 := congrFun this (s : WithOne S)
      simp only [Pi.single_eq_same] at h2
      rw [Pi.single_apply] at h2
      split_ifs at h2 with h3
      · exact WithOne.coe_injective h3
      · norm_num at h2
    · intro s t
      ext v : 1
      obtain ⟨a, x, hx, h⟩ := v.2
      apply Subtype.ext
      simp only [PC, ContinuousMap.coe_mk, ContinuousMap.comp_apply, h, P_single,
        WithOne.coe_mul, mul_assoc]
    · intro s
      refine ⟨?_, ?_⟩
      · apply Subtype.ext
        simp [PC, P_zero]
      · intro v hv
        rcases hv with hv | ⟨a, hv⟩
        · left
          simp [PC, hv, P_zero]
        · right
          refine ⟨(s : WithOne S) * a, ?_⟩
          simp [PC, hv, P_single]

