import TorusFiveArborOrbitRayBound
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k u v d n : ℕ} {I J : Type}
local notation "F" => ZMod 3
open Digits Duplex

def Form (b t N:ℕ):Prop:=∃f:Fin N→Point, ∃w:Fin N→Fin t, Board b univ f w

theorem Form.paint (H:Form b t N):Paint 3 (3^(b+1)) t N:=by
  obtain ⟨f,w,B⟩:=H
  refine ⟨f,w,?_⟩
  intro i j k ij ik jk L
  have K:=flat L
  exact ⟨fun E=>B.safe i (mem_univ i) j (mem_univ j) k (mem_univ k) ij ik jk E L,
    fun E=>B.safe i (mem_univ i) k (mem_univ k) j (mem_univ j) ik ij jk.symm E K.swap.line,
    fun E=>B.safe j (mem_univ j) k (mem_univ k) i (mem_univ i) jk ij.symm ik.symm E K.rotate.line⟩

theorem Form.upper (H:Form b t N):7*N≤11*t+10*3^b:=by
  obtain ⟨_,_,B⟩:=H
  simpa only [card_univ,Fintype.card_fin] using B.envelope

theorem form [Fintype I] [Fintype J] (f:I→Point) (w:I→J)
    (cnt:N≤Fintype.card I) (cols:Fintype.card J≤t)
    (sep:∀i j:I,w i=w j→((f i).1:F)=((f j).1:F)→i=j)
    (safe:∀i j l:I,i≠j→i≠l→j≠l→w i=w j→¬Line 3 (3^(b+1)) (f i) (f j) (f l)):
    Form b t N:=by
  obtain ⟨e⟩:Nonempty (Fin N ↪ I):=Function.Embedding.nonempty_of_card_le (by simpa using cnt)
  obtain ⟨m⟩:Nonempty (J ↪ Fin t):=Function.Embedding.nonempty_of_card_le (by simpa using cols)
  refine ⟨f ∘ e,m ∘ w ∘ e,⟨?_,?_⟩⟩
  · intro i _ j _ E C
    exact e.injective (sep (e i) (e j) (m.injective E) C)
  intro i _ j _ l _ A B C E
  exact safe _ _ _ (e.injective.ne A) (e.injective.ne B) (e.injective.ne C) (m.injective E)

theorem ordinary (H:u+d≤3^b) (G:v≤3*d):Form b (u+v) (3*u+2*v):=by
  obtain ⟨e⟩:Nonempty (Partial.Pre u d b):=by
    apply Function.Embedding.nonempty_of_card_le
    simpa using H
  obtain ⟨g⟩:Nonempty (Partial.Slot v d):=by
    apply Function.Embedding.nonempty_of_card_le
    simpa [mul_comm] using G
  apply form (Partial.ink e g) Partial.mark (by simp [Partial.Id,mul_comm]) (by simp)
  · intro i j E C
    apply Partial.unique E
    have Q:(Partial.col i).val ≡ (Partial.col j).val [MOD 3]:=by
      have W:=(ZMod.intCast_eq_intCast_iff _ _ 3).mp C
      exact Int.natCast_modEq_iff.mp W
    exact Fin.ext (Q.eq_of_lt_of_lt (Partial.col i).isLt (Partial.col j).isLt)
  intro i j l A B C E L
  exact Partial.avoid (flat L) A B C E

end Torus.Near.Trit
