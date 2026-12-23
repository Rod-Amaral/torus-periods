import TorusFiveVoteCombine
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d t k:ℕ} {f:ℕ→ZMod p} {A B C i j l r:ZMod p}

def Earns (p a t d n:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (f:ℕ→ZMod p) (A:ZMod p) :=
  Present p (a+t+2) f A ∧ ∀ k:ℕ,
    (∀ j<k, RoomAt p (a+t+1) (d+t+1+j) z f A) →
    heightIndex p (a+1)+d+2+2*t+k≤n

theorem Earns.up (h:Feasible p (a+t+3) (n+1) z)
    (v:Tint p (a+t+3) (d+t+1) z f)
    (pay:Earns p a t d n (child z i) (f ∘ put i) A)
    (out:Beyond p (a+t+2) f i A) :
    Earns p a (t+1) d (n+1) z f A := by
  obtain ⟨x,hx,c⟩ := pay.1
  obtain ⟨l,li,y,hy,ne⟩ := out
  refine ⟨⟨put i x,put_lt i hx,c⟩,?_⟩
  intro k extra
  have top := v.open_at h li hy ne
  have all : ∀ j<k+1, RoomAt p (a+t+1) (d+t+1+j) (child z i) (f ∘ put i) A := by
    rintro (_|j) hj
    · exact top
    rw [show d+t+1+j.succ=d+(t+1)+1+j by omega]
    exact (extra j (by omega)).down h.lip i
  have := pay.2 _ all
  omega

theorem Tint.first_earns (ha:0<a) (v:Tint p (a+t+2) (d+t) z f)
    (h:Feasible p (a+t+2) n z) (ne:A≠B) (li:l≠i)
    (fix:∀ x<p^(a+t+1), f (put i x)=A) (alt:∀ y<p^(a+t+1), f (put l y)=B) :
    Earns p a t d n z f A := by
  have q := Nat.pow_pos (prime p).pos (n:=a+t+1)
  refine ⟨⟨_,put_lt i q,fix _ q⟩,?_⟩
  intro k extra
  have more : ∀ j<k, Room p (a+t) (d+t+1+j) (child z i) :=
    fun j hj => ((extra j hj).down h.lip i).fill fix
  have e := v.price (a:=a+t) (by omega) h ne li fix alt more
  have g := index_steps p (a:=a+1) (by omega) t
  rw [show a+1+t=a+t+1 by omega] at g
  omega

theorem Tint.pair_earn (ha:0<a) (v:Tint p (a+t+2) (d+t) z f)
    (h:Feasible p (a+t+2) n z) (m:Moves p (a+t+2) f)
    (b:First p (a+t+1) f) :
    ∃ A B, A≠B ∧ Earns p a t d n z f A ∧ Earns p a t d n z f B := by
  obtain ⟨i,l,ne⟩ := b.shift m
  have li : l≠i := by rintro rfl;exact ne rfl
  exact ⟨_,_,ne,v.first_earns ha h ne li (b i) (b l),
    v.first_earns ha h ne.symm li.symm (b l) (b i)⟩

theorem Tint.initial_vote (ha:0<a) (v:Tint p (a+t+2) (d+t) z f)
    (h:Feasible p (a+t+2) n z) (m:Moves p (a+t+2) f)
    (b:First p (a+t+1) f) : Vote p (a+t+2) f (Earns p a t d n z f) := by
  obtain ⟨A,B,n,x,y⟩ := v.pair_earn ha h m b
  exact ⟨⟨_,x⟩,fun _ e => e.1,fun _ s => (n ((s _ x).trans (s _ y).symm)).elim⟩

#print axioms Earns.up
#print axioms Tint.initial_vote
end Torus.Pencil
