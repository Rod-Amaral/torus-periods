import TorusFiveArborFillNearest
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


theorem power_two (hp:p.Prime) (D:d+2≤p) (a:ℕ) : Works (p^a) 2 d := by
  intro α f V H J
  have B:Near.Bound (p^a) f V:=H.1
  have K:=H.2
  rw [mul_comm _ 2] at K
  obtain ⟨g,G⟩:=Near.splitDense hp B (by omega)
  obtain ⟨x,b,T⟩:=empty_slot hp J f g
  let U:=V.filter fun i=>g i=b
  have C:Clean p a f U:=by
    intro i I j J N
    obtain ⟨P,Y⟩:=mem_filter.mp I
    obtain ⟨Q,Z⟩:=mem_filter.mp J
    exact G i P j Q N (Y.trans Z.symm)
  obtain ⟨y,Y⟩:=nearest C (x:=x) (fun i I=>T i (mem_filter.mp I).1 (mem_filter.mp I).2)
  refine ⟨(x,y),?_⟩
  intro t c Q
  have M (i) (I:i∈V) (A:Pass (p^a) t c (f i)):g i≠b:=
    fun L=>exclude (Y i (mem_filter.mpr ⟨I,L⟩)) Q A
  apply Nat.lt_succ_of_le
  apply card_le_one.mpr
  intro i I j W
  obtain ⟨P,L⟩:=mem_filter.mp I
  obtain ⟨R,Z⟩:=mem_filter.mp W
  by_contra A
  have E:g i=g j:=by
    have X:=M _ P L
    have Y:=M _ R Z
    cases b <;>cases i₀:g i <;>cases j₀:g j <;>simp_all only [ne_eq,not_true_eq_false]
  exact exclude (G _ P _ R A E) L Z

def Margin (m d:ℕ):=∀p:ℕ,p.Prime → p∣m → d≤1 ∨ d+2≤p

theorem Margin.room (D:Margin m d) : Room m d:=by
  intro p P S
  have :=D p P S
  have :=P.two_le
  omega

theorem two (hm:0<m) (D:Margin m d) : Works m 2 d:=by
  apply assemble hm D.room
  intro p P S a
  let _:Fact p.Prime:=⟨P⟩
  rcases D _ P S with K|K
  · have L:d*d<p:=lt_of_le_of_lt (by nlinarith: d*d≤1) P.one_lt
    exact fun _ _ _=>prime L a _ 2 _ _
  exact power_two P K a

theorem two_complete (hm:0<m) (D:Margin m d) (B:Bound m 2 f V) (size:V.card+d=2*m) :
    ∃(κ:Type) (g:κ→Point) (U:Finset κ),U.card=d ∧ Supplied m 2 f V g U :=by
  rw [mul_comm 2] at size
  exact (two hm D).complete hm ⟨B,size.ge⟩ size

end Torus.Projection.Energy.Fill
