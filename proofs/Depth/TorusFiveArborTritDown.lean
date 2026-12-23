import TorusFiveArborTritLeaf
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k : ℕ} {I : Type} {U V:Finset I} {w:I→Fin t} {f:I→Point}
local notation "F" => ZMod 3
variable {x y z:Fin t} {i j l:I} {c:F}

def lower (q : ℕ) (A : Point) : Point := (A.1,A.2 / q)

/-- Removing one common low digit preserves the rule. -/
theorem raise_line {q k m:ℕ} {A B C : Point}
    (hb : B.2 ≡ A.2 [ZMOD q]) (hc : C.2 ≡ A.2 [ZMOD q])
    (hl : Line m (q^k) (lower q A) (lower q B) (lower q C)) :
    Line m (q^(k+1)) A B C := by
  obtain ⟨i,j,u,v,hx,hy,hz,hw⟩ := hl
  have lift {D : Point} {a : ℤ} (h : D.2 ≡ A.2 [ZMOD q])
      (hd : (lower q D).2 - (lower q A).2 ≡ a*v [ZMOD (q^k : ℕ)]) :
      D.2 - A.2 ≡ a*((q : ℤ)*v) [ZMOD (q^(k+1) : ℕ)] := by
    have d := Int.emod_add_mul_ediv D.2 q
    have e := Int.emod_add_mul_ediv A.2 q
    unfold Int.ModEq at h
    rw [h] at d
    have hd' : D.2 - A.2 = (q:ℤ)*(D.2/q-A.2/q) := by
      linear_combination e-d
    rw [hd',pow_succ',Nat.cast_mul,mul_left_comm a]
    exact hd.mul_left'
  exact ⟨i,j,u,q*v,hx,lift hb hy,hz,lift hc hw⟩



theorem Board.down (h:Board (b+1) U f w) (c:F) :
    Board b (part U (top f) c) (fun i=>lower 3 (f i)) w:=by
  constructor
  · intro i A j B
    exact h.sep i (mem_part.mp A).1 j (mem_part.mp B).1
  intro i A j B l C ij il jl E L
  have K (x) (X:x∈part U (top f) c) : (f x).2 ≡ (f i).2 [ZMOD (3:ℕ)]:=
    (ZMod.intCast_eq_intCast_iff _ _ 3).mp ((mem_part.mp X).2.trans (mem_part.mp A).2.symm)
  exact h.safe _ (mem_part.mp A).1 _ (mem_part.mp B).1 _ (mem_part.mp C).1 ij il jl E
    (raise_line (K j B) (K l C) L)

theorem Solid.share (H:Solid U f w) (pos:0<k):
    (rich U w k).card≤∑ c:F,(rich (part U (top f) c) w k).card:=by
  let G (c:F):=rich (part U (top f) c) w k
  have D:rich U w k⊆univ.biUnion G:=by
    intro z Z
    have B:=mem_rich.mp Z
    obtain ⟨i,A⟩:=card_pos.mp (pos.trans_le B)
    obtain ⟨C,E⟩:=mem_fibre.mp A
    refine mem_biUnion.mpr ⟨top f i,mem_univ _,mem_rich.mpr (B.trans (card_le_card ?_))⟩
    intro j J
    obtain ⟨L,Y⟩:=mem_fibre.mp J
    exact mem_fibre.mpr ⟨mem_part.mpr ⟨L,H j L i C (Y.trans E.symm)⟩,Y⟩
  exact (card_le_card D).trans card_biUnion_le

end Torus.Near.Trit
