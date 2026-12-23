import TorusFiveArborGapHit
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S:Finset (XY p)} {V:Finset I}

variable (h:Grid q p k d f) (w:AnchorCore q p d f S V)
  {x:ZMod q} (full:scene p f x⊆S) (wide:Wide q p d)
  {j:I} (ext:projection p f j∉S)
include h w full wide ext

theorem AnchorCore.align {m:ℤ} (same:∀ i∈V, ∀ j∈V, (f i).2 ≡ (f j).2 [ZMOD m])
    {i:I} (hi:i∈V) : step q f m i=step q f m j := by
  by_cases a:projection p f i∈S
  case neg => exact w.outside h same full wide a ext
  obtain ⟨l,u,lu,b,lo,uo,det0⟩ := w.link i hi a
  apply Eq.trans _ (w.outside h same full wide lo ext)
  by_contra v
  obtain ⟨c,ci⟩ := reach hi v
  have lu' : step q f m l=step q f m u := w.outside h same full wide lo uo
  have cl : l∈over V f m l c := mem_part.mpr ⟨w.out _ lo,rfl⟩
  have cu : u∈over V f m l c := by
    refine mem_part.mpr ⟨w.out _ uo,?_⟩
    change base q f u-c*step q f m u=base q f l-c*step q f m l
    rw [b,lu']
  apply h.cap l u i lu (fun e => lo (e.symm ▸ a)) (fun e => uo (e.symm ▸ a))
  apply (split h.co _ _ _).mpr
  exact ⟨tilt f V m same c _ l cl u cu i ci,(plane_det (Tree.prime p) _ _ _).mpr det0⟩

theorem AnchorCore.fix (b:ℕ) : ∀ i∈V, ∀ l∈V, (f i).2 ≡ (f l).2 [ZMOD (q^b:ℕ)] := by
  induction b with
  | zero => simp [Int.ModEq]
  | succ b ih =>
    let m:ℤ := ↑(q^b:ℕ)
    intro i hi l hl
    have e : (f i).2/m ≡ (f l).2/m [ZMOD q] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp ((w.align h full wide ext ih hi).trans
        (w.align h full wide ext ih hl).symm)
    have z := (e.mul_left' (c:=m)).add_left ((f i).2%m)
    rw [Int.emod_add_mul_ediv, show (f i).2%m=(f l).2%m from ih i hi l hl,
      Int.emod_add_mul_ediv] at z
    rw [pow_succ,Nat.cast_mul]
    exact z


end Torus.Near
