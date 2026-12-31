import OMAStatements.S_mo_331927
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_331927

theorem v_self_add {k} (V : KVec k) (x : V.Carrier) (h : V.add x x = x) : x = V.zero := by
  rw [← V.zero_add x, ← V.add_left_neg x, V.add_assoc, h]

theorem v_inv_smul {k} (V : KVec k) (c d) (h : k.mul c d = k.one) (v) :
    V.smul c (V.smul d v) = v := by
  rw [← V.mul_smul, h, V.one_smul]

def diagLin {k r} (A : Fin r → KVec k) (c : Fin r → k.Carrier) :
    KLin (finDirectSum A) (finDirectSum A) :=
  ⟨fun x i => (A i).smul (c i) (x i),
    funext fun i => v_self_add _ _ (((A i).smul_add _ _ _).symm.trans (congrArg _ ((A i).zero_add _))),
    fun u v => funext fun i => (A i).smul_add (c i) (u i) (v i),
    fun s v => funext fun i => by
      show (A i).smul _ ((A i).smul _ _) = (A i).smul _ ((A i).smul _ _)
      rw [← (A i).mul_smul, k.mul_comm, (A i).mul_smul]⟩

def compLin {k} {U V W : KVec k} (g : KLin V W) (f : KLin U V) : KLin U W :=
  ⟨fun x => g.toFun (f.toFun x), by rw [f.map_zero, g.map_zero],
    fun _ _ => by rw [f.map_add, g.map_add], fun _ _ => by rw [f.map_smul, g.map_smul]⟩

abbrev qF : KField :=
  ⟨ℚ, 0, 1, (· + ·), (- ·), (· * ·), (·⁻¹), zero_ne_one, add_assoc, add_comm, zero_add, add_zero,
    neg_add_cancel, mul_assoc, mul_comm, one_mul, mul_one, mul_add, fun _ => mul_inv_cancel₀⟩

abbrev qV (V : Type) [AddCommGroup V] [Module ℚ V] : KVec qF :=
  ⟨V, 0, (· + ·), (- ·), fun (r : ℚ) v => r • v, add_assoc, add_comm, zero_add, add_zero,
    neg_add_cancel, one_smul ℚ, mul_smul, smul_add, add_smul⟩

def qL {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) : KLin (qV V) (qV W) :=
  ⟨f, f.map_zero, f.map_add, f.map_smul⟩

end OMA.S_mo_331927

open OMA.S_mo_331927 in
theorem OMA.solution : type_of% @OMA.S_mo_331927.main := by
  refine ⟨fun k A A' B B' phi psi f ⟨a, ha⟩ => ⟨phi.toLin.toFun a, fun e => ha (by
    rw [← psi.left_inv (f.toFun a), ← phi.left_inv a, e, psi.invLin.map_zero])⟩, ?h,
    fun k r A B f' fT c hnz hs => ?_, ?_, ?_, ?_⟩
  · exact fun k r A B f' fT c hnz hs => by
      have hc : ∀ i, c i ≠ k.zero := fun i e =>
        let ⟨a, ha⟩ := hnz i
        ha (by rw [hs i a, e]; exact v_self_add _ _ (by rw [← B.add_smul, k.zero_add]))
      let D := KLinIso.mk (diagLin A c) (diagLin A fun i => k.inv (c i))
        (fun _ => funext fun i => v_inv_smul _ _ _ ((k.mul_comm _ _).trans (k.mul_inv_cancel _ (hc i))) _)
        (fun _ => funext fun i => v_inv_smul _ _ _ (k.mul_inv_cancel _ (hc i)) _)
      have h1 x : sumMapFun fT x = sumMapFun f' (D.toLin.toFun x) :=
        congrArg (finSum B) (funext fun i => (hs i _).trans ((f' i).map_smul _ _).symm)
      have h2 x : sumMapFun f' x = sumMapFun fT (D.invLin.toFun x) := by rw [h1, D.right_inv]
      exact ⟨hc, ⟨D, h1, h2⟩, fun b => ⟨fun ⟨x, e⟩ => ⟨_, (h1 x).symm.trans e⟩,
        fun ⟨x, e⟩ => ⟨_, (h2 x).symm.trans e⟩⟩⟩
  · obtain ⟨-, ⟨D, h1, h2⟩, him⟩ := ?h k r A B f' fT c hnz hs
    refine ⟨⟨Quot.congr (Equiv.refl _) fun _ _ => him _⟩, fun Q1 Q2 C1 C2 => ?_⟩
    have z2 x : C2.proj.toFun (sumMapFun fT x) = Q2.zero := by rw [h1]; apply C2.comp_zero
    have z1 x : C1.proj.toFun (sumMapFun f' x) = Q1.zero := by rw [h2]; apply C1.comp_zero
    have hu := C1.desc_comp _ _ z2
    have hv := C2.desc_comp _ _ z1
    exact ⟨⟨C1.desc _ _ z2, C2.desc _ _ z1,
      C1.uniq _ (compLin _ _) (.mk id rfl (fun _ _ => rfl) fun _ _ => rfl) fun b =>
        (congrArg _ (hu b)).trans (hv b),
      C2.uniq _ (compLin _ _) (.mk id rfl (fun _ _ => rfl) fun _ _ => rfl) fun b =>
        (congrArg _ (hv b)).trans (hu b)⟩, hu, hv⟩
  · refine ⟨qF, fun _ : Fin 2 => qV ℚ, qV ℚ, fun _ => qL .id, fun _ => qL (-.id), fun _ => (-1 : ℚ),
      (1 : ℚ), ?a, ?b, ⟨![(1 : ℚ), 0], by norm_num [sumMapFun, finSum, qL, qV]⟩, one_ne_zero,
      ⟨1, rfl⟩, ⟨1, rfl⟩, (?h _ _ _ _ _ _ _ ?a ?b).2.2⟩
    · exact fun _ => ⟨(1 : ℚ), neg_ne_zero.2 one_ne_zero⟩
    · exact fun _ _ => (neg_one_smul ℚ _).symm
  · exact ⟨qF, fun _ : Fin 2 => qV ℚ, qV ℚ, fun _ => qL .id, fun _ => qL 0, fun _ => (0 : ℚ),
      (1 : ℚ), fun _ _ => (zero_smul ℚ _).symm, rfl,
      ⟨![(1 : ℚ), 0], by simp [sumMapFun, finSum, qL, qV]⟩,
      fun ⟨x, e⟩ => by simp [sumMapFun, finSum, qL, qV] at e⟩
  · exact ⟨qF, qV ℚ, qV (ℚ × ℚ), qL (.inl ℚ ℚ ℚ), qL (.inr ℚ ℚ ℚ), (0, 1),
      fun _ _ => congrArg Prod.fst, fun _ _ => congrArg Prod.snd,
      ⟨1, fun e => one_ne_zero (congrArg Prod.fst e)⟩,
      ⟨1, fun e => one_ne_zero (congrArg Prod.snd e)⟩,
      fun c e => one_ne_zero ((congrArg Prod.snd (e 1)).trans (smul_zero c)), ⟨1, rfl⟩,
      fun ⟨_, e⟩ => zero_ne_one (congrArg Prod.snd e)⟩
