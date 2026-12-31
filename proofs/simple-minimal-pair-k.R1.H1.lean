import OMAReductions.R_simple_minimal_pair_k_R1
import Mathlib

-- Target step: simple-minimal-pair-k.R1.H1 (OMA.R_simple_minimal_pair_k_R1.H1)
namespace OMA.P_simple_minimal_pair_k_R1_H1

/-- Number of leading `true`s. -/
def hd (p : List Bool) : ℕ := p.findIdx (fun b => !b)

/-- Decoder: `true^k ++ false :: s` with `|s| = k` decodes to `s`. -/
def dec (p : List Bool) : Option (List Bool) :=
  if p.length = 2 * hd p + 1 then some (List.tail^[hd p + 1] p) else none

/-- The prefix-free machine. -/
def g : List Bool →. List Bool := fun p => Part.ofOption (dec p)

theorem iter_tail (n : ℕ) (l : List Bool) : List.tail^[n] l = l.drop n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    show List.tail^[n] l.tail = l.drop (n + 1)
    rw [ih]
    cases l <;> simp

theorem hd_enc (n : ℕ) (s : List Bool) : hd (List.replicate n true ++ false :: s) = n := by
  induction n with
  | zero => simp [hd, List.findIdx_cons]
  | succ n ih => simpa [hd, List.replicate_succ, List.findIdx_cons] using ih

theorem drop_enc (n : ℕ) (s : List Bool) :
    (List.replicate n true ++ false :: s).drop (n + 1) = s := by
  induction n with
  | zero => simp
  | succ n ih => simpa [List.replicate_succ] using ih

theorem dec_enc (s : List Bool) :
    dec (List.replicate s.length true ++ false :: s) = some s := by
  have hl : (List.replicate s.length true ++ false :: s).length = 2 * s.length + 1 := by
    rw [List.length_append, List.length_replicate, List.length_cons]; omega
  unfold dec
  rw [hd_enc, if_pos hl, iter_tail, drop_enc]

theorem dec_dom {p : List Bool} (h : (dec p).isSome) : p.length = 2 * hd p + 1 := by
  unfold dec at h
  by_contra hne
  rw [if_neg hne] at h
  simp at h

theorem hd_prefix {p q : List Bool} (hpq : p <+: q) (hp : p.length = 2 * hd p + 1) :
    hd q = hd p := by
  obtain ⟨t, rfl⟩ := hpq
  have h : hd p < p.length := by omega
  unfold hd at *
  first
    | rw [List.findIdx_append, if_pos h]
    | simp [List.findIdx_append, h]

theorem dec_primrec : Primrec dec := by
  have hk : Primrec (fun p : List Bool => p.findIdx (fun b => !b)) :=
    Primrec.list_findIdx Primrec.id (Primrec.not.comp₂ Primrec₂.right)
  have hk' : Primrec hd := hk
  have h1 : PrimrecPred (fun p : List Bool => p.length = 2 * hd p + 1) :=
    Primrec.eq.comp Primrec.list_length
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hk') (Primrec.const 1))
  have h2 : Primrec (fun p : List Bool => List.tail^[hd p + 1] p) :=
    Primrec.nat_iterate (Primrec.nat_add.comp hk' (Primrec.const 1)) Primrec.id
      (Primrec.list_tail.comp₂ Primrec₂.right)
  have h3 : Primrec (fun p : List Bool =>
      if p.length = 2 * hd p + 1 then some (List.tail^[hd p + 1] p) else none) :=
    Primrec.ite h1 (Primrec.option_some.comp h2) (Primrec.const none)
  exact h3

theorem mem_g_enc (s : List Bool) : s ∈ g (List.replicate s.length true ++ false :: s) := by
  show s ∈ Part.ofOption (dec (List.replicate s.length true ++ false :: s))
  rw [dec_enc]
  simp

theorem g_machine : OMA.S_simple_minimal_pair_k.IsMachine g := by
  unfold OMA.S_simple_minimal_pair_k.IsMachine
  refine ⟨dec_primrec.to_comp.ofOption, ?_, ?_⟩
  · intro p q hne hp hq hpq
    have hp' : (dec p).isSome := by simpa [g, Part.ofOption_dom] using hp
    have hq' : (dec q).isSome := by simpa [g, Part.ofOption_dom] using hq
    have e1 := dec_dom hp'
    have e2 := dec_dom hq'
    have e3 := hd_prefix hpq e1
    exact hne (hpq.eq_of_length (by omega))
  · intro s
    exact ⟨List.replicate s.length true ++ false :: s, mem_g_enc s⟩

theorem KM_g_le (s : List Bool) :
    OMA.S_simple_minimal_pair_k.KM g s ≤ 2 * s.length + 1 := by
  unfold OMA.S_simple_minimal_pair_k.KM
  apply Nat.sInf_le
  show ∃ p : List Bool, p.length = 2 * s.length + 1 ∧ s ∈ g p
  refine ⟨List.replicate s.length true ++ false :: s, ?_, mem_g_enc s⟩
  rw [List.length_append, List.length_replicate, List.length_cons]; omega

end OMA.P_simple_minimal_pair_k_R1_H1

open OMA.P_simple_minimal_pair_k_R1_H1 in
theorem OMA.solution : OMA.R_simple_minimal_pair_k_R1.H1 := by
  unfold OMA.R_simple_minimal_pair_k_R1.H1
  intro K hK hU
  exfalso
  unfold OMA.S_simple_minimal_pair_k.IsUniversalK at hU
  obtain ⟨c, hc⟩ := hU.2 g g_machine
  have hb : ∀ v : Fin (c + 4) → Bool, K (List.ofFn v) < 3 * c + 10 := by
    intro v
    have h1 := hc (List.ofFn v)
    have h2 := KM_g_le (List.ofFn v)
    simp only [List.length_ofFn] at h2
    omega
  let F : (Fin (c + 4) → Bool) → Fin (3 * c + 10) := fun v => ⟨K (List.ofFn v), hb v⟩
  have hF : Function.Injective F := by
    intro v w h
    have h' : K (List.ofFn v) = K (List.ofFn w) := congrArg Fin.val h
    exact List.ofFn_injective (hK h')
  have hcard : 2 ^ (c + 4) ≤ 3 * c + 10 := by
    simpa using Fintype.card_le_of_injective F hF
  have h2 : c < 2 ^ c := Nat.lt_two_pow_self
  have h3 : 2 ^ (c + 4) = 16 * 2 ^ c := by ring
  omega
