import TorusFiveSixLift

/-! Any two indices in the 2 by 2 component lie together in one of
two parallel lines, each carrying six indices in case of equality. -/
namespace Torus.BinaryCases.Six
open Finset Tall

def mark (x y z : XY 2) : Bit := if x.1 = y.1 then z.1 else
  if x.2 = y.2 then z.2 else z.1+z.2

theorem together : ∀ x y, mark x y x = mark x y y := by decide

set_option synthInstance.maxSize 3000 in
theorem collinear : ∀ x y a b c, mark x y a = mark x y b → mark x y a = mark x y c →
    det a b c = 0 := by decide +kernel

abbrev I := Fin 12

theorem no18 : ¬ HasCap 6 18 12 := by
  rintro ⟨f,cap⟩
  let T (i : I) := xy 3 (f i)
  have inject : Function.Injective T := by
    intro i j ij
    let a := xy 2 (f i)
    let b := xy 2 (f j)
    let w (k : I) := mark a b (xy 2 (f k))
    let S (x : Bit) := part univ w x
    have same {x : Bit} {u : I} (hu : u ∈ S x) : w u = x := (mem_part.mp hu).2
    have lift (x : Bit) (n : ℕ) (e : Fin n ≃ ↥(S x)) : Cap 3 9 (fun k => f (e k)) := by
      intro r s t rs rt st h
      have inj : Function.Injective (fun k => (e k).val) :=
        fun _ _ he => e.injective (Subtype.ext he)
      apply cap _ _ _ (inj.ne rs) (inj.ne rt) (inj.ne st)
      apply (split (r:=2) (s:=2) (u:=3) (v:=9) (by decide) _ _ _).mpr
      refine ⟨?_,h⟩
      rw [plane_det Nat.prime_two]
      exact collinear a b _ _ _ ((same (e r).property).trans (same (e s).property).symm)
        ((same (e r).property).trans (same (e t).property).symm)
    have small (x) : (S x).card ≤ 6 :=
      row_bound (by decide : 0 < 3) ⟨_,lift x _ (equivFin (S x)).symm⟩
    have sum : (S 0).card + (S 1).card = 12 := by
      have h := Average.total univ w
      rw [show (univ : Finset Bit) = {0,1} by decide,sum_insert (by decide),
        sum_singleton,card_univ,Fintype.card_fin] at h
      exact h
    have card : (S (w i)).card = 6 := by
      have := small 0
      have := small 1
      rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) (w i) with h|h <;> rw [h] <;> omega
    let e := (equivFinOfCardEq card).symm
    obtain ⟨u,hu⟩ := e.surjective ⟨i,mem_part.mpr ⟨mem_univ _,rfl⟩⟩
    obtain ⟨v,hv⟩ := e.surjective ⟨j,mem_part.mpr ⟨mem_univ _,(together a b).symm⟩⟩
    have ut : (e u).val = i := congrArg Subtype.val hu
    have vt : (e v).val = j := congrArg Subtype.val hv
    have uv : u = v := distinct (lift _ _ e) (show T (e u) = T (e v) by rwa [ut,vt])
    exact ut.symm.trans ((congrArg (fun k => (e k).val) uv).trans vt)
  have bound := Fintype.card_le_of_injective T inject
  simp [I,XY,ZMod.card] at bound

#print axioms no18
end Torus.BinaryCases.Six
