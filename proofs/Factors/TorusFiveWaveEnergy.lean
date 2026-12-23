import TorusFiveWaveMutual
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

noncomputable def copies (p:ℕ) [Fact p.Prime] (f:I→Point) (i:I) :=
  (univ.filter fun j => xy p (f j)=xy p (f i)).card

theorem Board.energy (h : Board q p f) (b:Test q p) :
    ∑ i:I, copies p f i ≤ 8*q^2 := by
  have cmp (c:Q) : ∑ i ∈ slice f (0:Q) c, copies p f i ≤ 8*q := by
    have le := h.moment_at c b
    rw [←sum_card_fiberwise_eq_card_filter _ _ (fun j => xy p (f j))] at le
    unfold oval at le
    rw [sum_image (h.spectrum 0 c).2.2.2] at le
    exact le
  have a : ∑ c:Q, ∑ i ∈ slice f (0:Q) c, copies p f i ≤ ∑ _c:Q, 8*q :=
    sum_le_sum fun c _ => cmp c
  unfold slice at a
  rw [sum_fiberwise _ (fun i => shear (0:Q) (f i)),sum_const,card_univ,ZMod.card,smul_eq_mul] at a
  exact a.trans (by ring_nf;exact le_rfl)

omit [Fintype I] in
theorem offset_eq {i j:I} (e:xy p (f i)=xy p (f j)) (t:Option P) :
    offset t (f i)=offset t (f j) := by
  simp only [xy,Prod.mk.injEq] at e
  cases t <;> simp [offset,col,low,e.1,e.2]

omit [Fintype I] in
theorem pin {i j:I} {t s:Option P} (d : t≠s)
    (a:offset t (f i)=offset t (f j)) (b:offset s (f i)=offset s (f j)) :
    xy p (f i)=xy p (f j) := by
  have eq : col p (f i)=col p (f j) := by
    cases t with
    | none => exact a
    | some t =>
      cases s with
      | none => exact b
      | some s =>
        have ne : t≠s := fun e => d (congrArg some e)
        simp only [offset] at a b
        apply sub_eq_zero.mp
        apply (mul_eq_zero.mp (show (t-s)*(col p (f i)-col p (f j))=0 from by
          linear_combination b-a)).resolve_left (sub_ne_zero.mpr ne)
  have v : low p (f i)=low p (f j) := by
    cases t <;> cases s <;> simp_all [offset]
  exact Prod.ext eq v

#print axioms Board.energy
end Torus.Bridge
