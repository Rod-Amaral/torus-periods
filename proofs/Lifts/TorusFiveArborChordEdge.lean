import TorusFiveArborChordPlane
namespace Torus.Compression.Repair
open Finset
open scoped Classical
namespace Chord
variable {n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {i j k l:Fin n}
variable {G:Finset (Fin n × Fin n)}
variable {x y z:Idx G} {e:↥G} {L:Idx G→ZMod p}

def Proper (G:Finset (Fin n × Fin n)) (c:Fin n→ZMod p):Prop:=
  ∀e:↥G,c e.val.1≠c e.val.2

def slot (q:ℕ) (G:Finset (Fin n × Fin n)) (L:Idx G→ZMod p) (x:Idx G):Point:=
  add p 0 (point p q G x) (L x)

theorem chord (D:p≠q) (L:Idx G→ZMod p) (i j:Fin n) (e:↥G):
    Line p p (slot q G L (.inl i)) (slot q G L (.inl j)) (slot q G L (.inr e)) ↔
      L (.inl i)=L (.inl j):=by
  rw [plane_line (Fact.out:p.Prime)]
  simp [slot,add,point,nz D.symm,eq_comm]
  rw [eq_comm,sub_eq_zero,eq_comm]

theorem clear (D:p≠q) (C:Proper G (fun i=>L (.inl i))) (i j:Fin n) (e:↥G)
    (Q:tag i+tag j=tag e.val.1+tag e.val.2):
    ¬Line p p (slot q G L (.inl i)) (slot q G L (.inl j)) (slot q G L (.inr e)):=by
  rw [chord D]
  rcases sidon Q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact C e
  exact (C e).symm

theorem none₁ (i j k:Fin n):tag i+tag j+tag k≠0:=by
  have:=low i;have:=low j;have:=low k;have:=large n;omega

theorem none₂ (i:Fin n) (e f:↥G):tag i+ -(tag e.val.1+tag e.val.2)+ -(tag f.val.1+tag f.val.2)≠0:=by
  have:=high i;have:=low e.val.1;have:=low e.val.2
  have:=low f.val.1;have:=low f.val.2;have:=large n;omega

theorem none₃ (e f g:↥G):code G (.inr e)+code G (.inr f)+code G (.inr g)≠0:=by
  simp only [code]
  have:=low e.val.1;have:=low e.val.2;have:=low f.val.1;have:=low f.val.2
  have:=low g.val.1;have:=low g.val.2;have:=large n;omega

theorem cycle {A B C:Point} (E:Line p p A B C):Line p p B C A:=by
  rw [plane_line (Fact.out:p.Prime)] at E ⊢
  linear_combination E

theorem separation (D:p≠q) (C:Proper G (fun i=>L (.inl i))) (x y z:Idx G)
    (N:code G x+code G y+code G z=0):
    ¬Line p p (slot q G L x) (slot q G L y) (slot q G L z):=by
  intro M
  rcases x with i|e <;>rcases y with j|f <;>rcases z with k|g <;>simp only [code] at N
  · exact none₁ i j k N
  · exact clear D C i j g (by linear_combination N) M
  · exact clear D C k i f (by linear_combination N) (cycle (cycle M))
  · exact none₂ i f g N
  · exact clear D C j k e (by linear_combination N) (cycle M)
  · exact none₂ j e g (by linear_combination N)
  · exact none₂ k e f (by linear_combination N)
  exact none₃ e f g N

end Chord

end Torus.Compression.Repair
