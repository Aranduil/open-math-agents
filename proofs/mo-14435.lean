import OMAStatements.S_mo_14435
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_14435

variable {L : FOSig} {M N : Struct L} {φ : M.Dom → N.Dom}

theorem p14435_elem_inj (h : IsElemEmb M N φ) : Function.Injective φ :=
  fun x y => (h (k := 2) (.eq (.var 0) (.var 1)) ![x, y]).2

theorem p14435_elem_strong (h : IsElemEmb M N φ) : IsStrongHom M N φ :=
  ⟨fun f v => Eq.symm (by
    simpa [Eval, evalTerm] using h (.eq (.app f fun i => .var i.castSucc) (.var (Fin.last _)))
      (Fin.snoc v (M.func f v))), fun r => h (.rel r .var)⟩

theorem p14435_sol : type_of% @OMA.S_mo_14435.main := by
  have q : ¬Function.Injective (fun _ : Bool => ()) := fun h => nomatch @h false true rfl
  refine ⟨⟨fun _ _ _ h => ⟨p14435_elem_inj h, p14435_elem_strong h⟩,
      fun _ _ _ h => ⟨h.1, fun r v => (h.2 r v).1⟩, ?_⟩,
    ⟨fun _ _ _ => ⟨fun h => ⟨(p14435_elem_strong h).1, h⟩, And.right⟩,
     fun _ _ _ d => ⟨fun h => ⟨(p14435_elem_strong h).1, fun r v => (h r v).1⟩,
       fun h _ ψ ρ => ⟨h.2 ψ ρ, fun a => (d ψ ρ).resolve_right
         fun b => h.2 (.imp ψ .falsum) ρ b a⟩⟩⟩,
    ⟨⟨nofun, fun {n} r => match n, r with | 1, () => fun _ _ => trivial⟩, Function.bijective_id,
      fun h => nomatch (h.2 (n := 1) () fun _ => false).2 trivial⟩,
    ⟨⟨nofun, fun {n} r => match n, r with | 1, () => fun _ => .rfl⟩, q,
      fun h => q (p14435_elem_inj @h)⟩,
    ⟨nofun, fun {n} r => match n, r with | 1, () => fun _ => ⟨False.elim, nofun⟩⟩,
    fun _ _ _ => rfl,
    fun h => (h (.all (.imp (.rel (n := 1) () .var) .falsum)) Fin.elim0).1 (fun _ => id) true rfl⟩
  rintro L M N φ ⟨⟨hf, hr⟩, ψ, ⟨_, hr'⟩, h1, h2⟩ k f
  have t : ∀ {k} (ρ : Fin k → M.Dom) s, evalTerm N (fun i => φ (ρ i)) s = φ (evalTerm M ρ s) :=
    fun ρ s => by induction s <;> simp [evalTerm, *]
  induction f with (intro ρ; simp only [Eval, t, (Function.LeftInverse.injective h1).eq_iff])
  | rel r => exact ⟨hr r _, fun h => by simpa only [h1] using hr' r _ h⟩
  | imp _ _ a b => exact imp_congr (a ρ) (b ρ)
  | all _ ih =>
    rw [(Function.RightInverse.surjective h2).forall]
    exact forall_congr' fun _ =>
      (ih _).trans (iff_of_eq (congrArg _ (funext (Fin.cases rfl fun _ => rfl))))

end OMA.S_mo_14435

theorem OMA.solution : type_of% @OMA.S_mo_14435.main := OMA.S_mo_14435.p14435_sol
