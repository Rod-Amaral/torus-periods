import TorusFiveTwinGridLinks
namespace Torus.Weave
open Torus.Sixteen Finset

open scoped Classical
variable {m:ℕ} {a b:H} {x y z:V} {d e f g u v w:U} {i j k l:Fin m}

structure Sound (B:Plate m) (u v d e f:U) (Z:Demand) : Prop where
  ok : Z.ok=true
  x : Z.x=true → B.dbl u v d
  y : Z.y=true → B.dbl u v e
  z : Z.z=true → B.dbl u v f

theorem trivial_sound (B:Plate m) (u v d e f:U) :
    Sound B u v d e f ⟨true,false,false,false⟩:=⟨rfl,by simp,by simp,by simp⟩

theorem active_sound {X Y Z:Bool} (A:Prop) [Decidable A]
    (x:B.dbl u v d→X=true) (y:B.dbl u v e→Y=true) (z:B.dbl u v f→Z=true)
    (p:B.dbl u v d ∨ B.dbl u v e ∨ B.dbl u v f)
    (q:A→B.dbl u v d ∧ B.dbl u v e ∧ B.dbl u v f) :
    Sound B u v d e f ⟨true && (if A then X && Y && Z else X || Y || Z),
      X && !Y && !Z,Y && !X && !Z,Z && !X && !Y⟩:=by
  constructor
  · simp only [Bool.true_and]
    split
    · rename_i h;obtain ⟨a,b,c⟩:=q h;simp [x a,y b,z c]
    rcases p with h|h|h
    · simp [x h]
    · simp [y h]
    · simp [z h]
  all_goals
    intro E
    rcases p with h|h|h
    all_goals first | exact h | simp [x h] at E | simp [y h] at E | simp [z h] at E


variable {B:Plate m} {S T R:Side}

theorem Links.sound (h:Links B u X e f S T R) (L:Short B) (v:U) :
    Sound B u v X e f (ask m (B.n u) S T R (B.cnt u v) (B.cnt u (v+X))
      (B.cnt u (v+e)) (B.cnt u (v+f))):=by
  unfold ask
  split
  · exact trivial_sound _ _ _ _ _ _
  rename_i ha
  have E:=Nat.pos_of_ne_zero ha
  obtain ⟨hd,he,hf,de,df,ef⟩:=h.ax
  have ax:=L.vertical
  have ay:=L.horizontal e he de.symm
  have az:=L.horizontal f hf df.symm
  have P:=h.x.room (L.all _) hd E
  have Q:=h.y.room (L.all _) he E
  have R':=h.z.room (L.all _) hf E
  rw [ax] at P
  rw [ay] at Q
  rw [az] at R'
  dsimp only
  rw [decide_eq_true (And.intro P (And.intro Q R'))]
  split
  · exact trivial_sound _ _ _ _ _ _
  rename_i ng
  have gap:¬B.gap u v:=by
    rintro ⟨l,g,hg,nt,n,r⟩
    apply ng
    right
    refine ⟨l,?_⟩
    rcases (h.ax.some hg).resolve_left nt with rfl|rfl
    · exact .inl (by simp [vacant,h.y.size,n,r])
    · exact .inr (by simp [vacant,h.z.size,n,r])
  apply active_sound
  · intro p
    have X':=h.x.allow (L.all _) hd p
    rw [ax] at X'
    simp [X',h.y.still (L.all _) he hd de p,h.z.still (L.all _) hf hd df p]
  · intro p
    have Y':=h.y.allow (L.all _) he p
    rw [ay] at Y'
    simp [Y',h.x.still (L.all _) hd he de.symm p,h.z.still (L.all _) hf he ef p]
  · intro p
    have Z':=h.z.allow (L.all _) hf p
    rw [az] at Z'
    simp [Z',h.x.still (L.all _) hd hf df.symm p,h.y.still (L.all _) he hf ef.symm p]
  · have ne:B.cnt u v≠1:=fun e=>ng (.inl e)
    obtain ⟨g,hg,hp⟩:=B.hatch L gap (by omega)
    rcases h.ax.some hg with rfl|rfl|rfl <;> tauto
  intro r
  exact ⟨B.triangle L gap r hd,B.triangle L gap r he,B.triangle L gap r hf⟩

#print axioms Links.sound

end Torus.Weave
