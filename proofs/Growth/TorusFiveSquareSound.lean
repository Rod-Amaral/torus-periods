import TorusFiveSquareLinks
namespace Torus.Sixteen
open Finset
open scoped Classical
variable {a b c r s t:H} {x y z w v:V} {d e f g:U} {i j k l:I}

variable {u v w:U} {B:Board} {S T R:Side}

structure Sound (B:Board) (u v d e f:U) (Z:Demand) : Prop where
  ok : Z.ok=true
  x : Z.x=true → B.dbl u v d
  y : Z.y=true → B.dbl u v e
  z : Z.z=true → B.dbl u v f

theorem trivial_sound (B:Board) (u v d e f:U) :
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

theorem Links.sound (h:Links B u d e f S T R) (v:U) :
    Sound B u v d e f (demand (B.n u) S T R (B.cnt u v) (B.cnt u (v+d))
      (B.cnt u (v+e)) (B.cnt u (v+f))):=by
  unfold demand
  split
  · exact trivial_sound _ _ _ _ _ _
  rename_i ha
  have E:=Nat.pos_of_ne_zero ha
  dsimp only
  rw [decide_eq_true (And.intro (h.x.space h.ax.1 E)
    (And.intro (h.y.space h.ax.2.1 E) (h.z.space h.ax.2.2.1 E)))]
  split
  · exact trivial_sound _ _ _ _ _ _
  rename_i ng
  have gap:¬B.gap u v:=by
    rintro ⟨l,g,hg,n,m⟩
    apply ng
    right
    refine ⟨l,?_⟩
    rcases h.ax.some hg with rfl|rfl|rfl
    · exact .inl (by simp [vacant,h.x.size,n,m])
    · exact .inr (.inl (by simp [vacant,h.y.size,n,m]))
    · exact .inr (.inr (by simp [vacant,h.z.size,n,m]))
  apply active_sound _ (h.x.free h.ax.1) (h.y.free h.ax.2.1) (h.z.free h.ax.2.2.1)
  · have ne:B.cnt u v≠1:=fun e=>ng (.inl e)
    obtain ⟨g,hg,hp⟩:=B.hatch gap (by omega)
    rcases h.ax.some hg with rfl|rfl|rfl <;> tauto
  intro m
  exact ⟨B.triangle gap m h.ax.1,B.triangle gap m h.ax.2.1,B.triangle gap m h.ax.2.2.1⟩

#print axioms Links.sound

end Torus.Sixteen
