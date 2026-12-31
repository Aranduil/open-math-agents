import OMAReductions.R_lambda_74_bits_R1
import Mathlib

namespace OMA.P_lambda_74_bits_R1_H1

open OMA.S_lambda_74_bits Relation

lemma lift_lift_add (d e j p t) (h : j ≤ e) :
    lift d (j + p) (lift e p t) = lift (d + e) p t := by
  induction t generalizing p <;> grind [lift]

lemma lift_lift_comm (d e j p t) :
    lift d (e + j + p) (lift e p t) = lift e p (lift d (j + p) t) := by
  induction t generalizing p <;> grind [lift]

lemma lift_inst_le (d m j u t) :
    lift d m (inst u (j + m) t) = inst u (d + j + m) (lift d m t) := by
  induction t generalizing m <;> have := lift_lift_add d (j + m) m 0 u <;> grind [lift, inst]

lemma lift_inst_ge (d c n u t) :
    lift d (c + n) (inst u n t) = inst (lift d c u) n (lift d (c + n + 1) t) := by
  induction t generalizing n <;> have := lift_lift_comm d n c 0 u <;> grind [lift, inst]

lemma inst_lift (u t n) : inst u n (lift 1 n t) = t := by
  induction t generalizing n <;> grind [lift, inst]

lemma inst_inst (u v t c n) :
    inst u (c + n) (inst v n t) = inst (inst u c v) n (inst u (c + n + 1) t) := by
  induction t generalizing n <;> have := lift_inst_le n 0 c u v <;>
    have := lift_lift_add 1 (c + n) n 0 u <;>
    have := inst_lift (inst u c v) (lift (c + n) 0 u) n <;> grind [lift, inst]

inductive Par : Term → Term → Prop
  | var (k) : Par (.var k) (.var k)
  | lam {t t'} : Par t t' → Par (.lam t) (.lam t')
  | app {f f' a a'} : Par f f' → Par a a' → Par (.app f a) (.app f' a')
  | beta {t t' u u'} : Par t t' → Par u u' → Par (.app (.lam t) u) (inst u' 0 t')

lemma par_refl (t) : Par t t := by
  induction t <;> constructor <;> assumption

lemma step_to_par {t u} (h : Step t u) : Par t u := by
  induction h <;> constructor <;> solve_by_elim [par_refl]

lemma par_to_steps {t u} (h : Par t u) : ReflTransGen Step t u := by
  have A : ∀ {f f' a a'}, ReflTransGen Step f f' → ReflTransGen Step a a' →
      ReflTransGen Step (.app f a) (.app f' a') := fun hf ha =>
    (hf.lift (Term.app · _) fun _ _ => .appL _).trans (ha.lift (Term.app _) fun _ _ => .appR _)
  induction h with
  | var => exact .refl
  | lam _ ih => exact ih.lift Term.lam fun _ _ => .lam
  | app _ _ ihf iha => exact A ihf iha
  | beta _ _ iht ihu => exact (A (iht.lift Term.lam fun _ _ => .lam) ihu).tail (.beta _ _)

lemma par_lift {t t'} (d c) (h : Par t t') : Par (lift d c t) (lift d c t') := by
  induction h generalizing c with
  | var => exact par_refl _
  | _ => (try erw [lift_inst_ge d c 0]) <;> constructor <;> apply_assumption

lemma par_inst {t t' u u'} (c) (ht : Par t t') (hu : Par u u') :
    Par (inst u c t) (inst u' c t') := by
  induction ht generalizing c with
  | var k =>
    simp only [inst]
    split_ifs
    exacts [par_refl _, par_lift c 0 hu, par_refl _]
  | _ => (try erw [inst_inst _ _ _ c 0]) <;> constructor <;> apply_assumption

def cd : Term → Term
  | .var k => .var k
  | .lam t => .lam (cd t)
  | .app (.lam t) u => inst (cd u) 0 (cd t)
  | .app f a => .app (cd f) (cd a)

lemma par_cd {t u} (h : Par t u) : Par u (cd t) := by
  induction h with
  | var => exact .var _
  | lam _ ih => exact .lam ih
  | beta _ _ iht ihu => exact par_inst 0 iht ihu
  | @app f _ _ _ hf _ ihf iha =>
    cases f with
    | lam =>
      cases hf
      cases ihf with
      | lam h => exact .beta h iha
    | _ => exact .app ihf iha

lemma normal_app {f a} (h : (Term.app f a).IsNormal) : f.IsNormal ∧ a.IsNormal := by
  cases f <;> simp_all [Term.IsNormal]

lemma normal_no_step {t u} (s : Step t u) : ¬t.IsNormal := by
  induction s with
  | beta => exact id
  | appL _ _ ih => exact fun h => ih (normal_app h).1
  | appR _ _ ih => exact fun h => ih (normal_app h).2
  | lam _ ih => exact ih

lemma preserves (t u) (h : ReflTransGen Step t u) : HasNormalForm t → HasNormalForm u :=
    fun ⟨n, htn, hn⟩ => by
  have S := reflTransGen_closed fun _ _ => par_to_steps
  obtain ⟨w, huw, hnw⟩ := church_rosser (r := Par)
    (fun a _ _ h h' => ⟨cd a, .single (par_cd h), .single (par_cd h')⟩)
    (h.lift id fun _ _ => step_to_par) (htn.lift id fun _ _ => step_to_par)
  obtain rfl | ⟨_, s, _⟩ := (S _ _ hnw).cases_head
  exacts [⟨_, S _ _ huw, hn⟩, (normal_no_step s hn).elim]

inductive Head : Term → Term → Prop
  | beta (b a) : Head (.app (.lam b) a) (inst a 0 b)
  | appL {f f'} (a) : Head f f' → Head (.app f a) (.app f' a)

lemma head_det {t u v} (h : Head t u) (h' : Head t v) : u = v := by
  induction h generalizing v <;> cases h' <;> first | rfl | contradiction | (congr 1; solve_by_elim)

lemma head_lift {t t'} (d c) (h : Head t t') : Head (lift d c t) (lift d c t') := by
  induction h <;> (try erw [lift_inst_ge d c 0]) <;> constructor <;> assumption

lemma head_inst {t t'} (u c) (h : Head t t') :
    Head (inst u c t) (inst u c t') := by
  induction h <;> (try erw [inst_inst _ _ _ c 0]) <;> constructor <;> assumption

inductive Std : Term → Term → Prop
  | var {t k} : ReflTransGen Head t (.var k) → Std t (.var k)
  | lam {t b b'} : ReflTransGen Head t (.lam b) → Std b b' → Std t (.lam b')
  | app {t f f' a a'} : ReflTransGen Head t (.app f a) → Std f f' → Std a a' → Std t (.app f' a')

lemma std_refl (t) : Std t t := by
  induction t <;> constructor <;> trivial

lemma std_heads {t u v} (h : ReflTransGen Head t u) (s : Std u v) : Std t v := by
  cases s <;> constructor <;> solve_by_elim [h.trans]

lemma std_lift {t t'} (d) (h : Std t t') (c) : Std (lift d c t) (lift d c t') := by
  induction h generalizing c <;>
    have H := ‹ReflTransGen Head _ _›.lift (lift d c) fun _ _ => head_lift d c
  case var => exact std_heads H (std_refl _)
  all_goals constructor <;> solve_by_elim

lemma std_inst {t t' u u'} (h : Std t t') (hu : Std u u') (c) :
    Std (inst u c t) (inst u' c t') := by
  induction h generalizing c <;>
    have H := ‹ReflTransGen Head _ _›.lift (inst u c) fun _ _ => head_inst u c
  case var =>
    refine std_heads H ?_
    simp only [inst]
    split_ifs
    exacts [std_refl _, std_lift c hu 0, std_refl _]
  all_goals constructor <;> solve_by_elim

lemma std_step {t u v} (s : Step u v) (h : Std t u) : Std t v := by
  induction s generalizing t with
  | beta =>
    rcases h with _ | _ | ⟨h, _ | ⟨hf, hb⟩, ha⟩
    exact std_heads ((h.trans (hf.lift (Term.app · _) fun _ _ => .appL _)).tail (.beta _ _))
      (std_inst hb ha 0)
  | _ => cases h; constructor <;> solve_by_elim

lemma std_normal {t n} (h : Std t n) (hn : n.IsNormal) :
    ∃ w, ReflTransGen Head t w ∧ (∀ x, ¬Head w x) ∧ ∀ b, w = .lam b → ∃ b', n = .lam b' := by
  induction h with
  | var h => exact ⟨_, h, fun _ => nofun, nofun⟩
  | lam h => exact ⟨_, h, fun _ => nofun, fun _ _ => ⟨_, rfl⟩⟩
  | @app _ _ _ a _ h _ _ ih =>
    obtain ⟨w, hw, hx, hl⟩ := ih (normal_app hn).1
    refine ⟨.app w a, h.trans (hw.lift (Term.app · a) fun _ _ => .appL _), fun x s => ?_, nofun⟩
    cases s with
    | beta =>
      obtain ⟨_, rfl⟩ := hl _ rfl
      exact hn
    | appL _ s => exact hx _ s

lemma no_nf (f : ℕ → Term) (hf : ∀ r, Head (f r) (f (r + 1))) : ¬HasNormalForm (f 0) := by
  rintro ⟨n, htn, hn⟩
  have hs : Std (f 0) n := by
    clear hn
    induction htn <;> solve_by_elim [std_refl, std_step]
  obtain ⟨w, hw, hx, -⟩ := std_normal hs hn
  obtain ⟨m, rfl⟩ : ∃ m, w = f m := by
    clear hx
    induction hw with
    | refl => exact ⟨0, rfl⟩
    | tail _ s ih =>
      obtain ⟨m, rfl⟩ := ih
      exact ⟨_, head_det s (hf m)⟩
  exact hx _ (hf m)

end OMA.P_lambda_74_bits_R1_H1

theorem OMA.solution : OMA.R_lambda_74_bits_R1.H1 :=
  ⟨OMA.P_lambda_74_bits_R1_H1.preserves, fun _ ⟨f, h, hf⟩ =>
    h ▸ OMA.P_lambda_74_bits_R1_H1.no_nf f fun r => by
      obtain ⟨b, a, l, h, h'⟩ := hf r
      rw [h, h']
      exact List.foldl_rel (.beta b a) fun _ _ _ _ => .appL _⟩
