import TorusFiveArborSixthHeavy
namespace Torus.Pencil.Trio.Reach
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

open Torus.Pencil.Trio.Gain
variable {h m:ZMod 3} {p q:ℤ} {W:ℕ→ℤ}

namespace Sixth
open Torus.Pencil.Arbor Torus.Pencil.Fuse.Arbor

variable {F:Matrix3}

theorem avoids (D:Sheet z p i r) (G:Sheet z p l r) (li:l≠i)
    (X:4≤total (labels z p i r) c) (k m:T):labels z p l r k m≠c:=by
  intro e
  have P:=G.shared D li.symm k m
  rw [e] at P
  omega

theorem elsewhere (G:Sheet z p l r) (D:Sheet z p i r) (li:l≠i)
    (X:4≤total (labels z p i r) c) (N:s≠c):∃m:T,labels z p l r 0 m=s:=by
  obtain ⟨a,b,F⟩:=G.live 0
  have M:=mem_univ s
  rw [three c _ _ (avoids D G li X 0 a).symm (avoids D G li X 0 b).symm F,
    mem_insert,mem_insert,mem_singleton] at M
  rcases M with e|e|e
  · contradiction
  · exact ⟨a,e.symm⟩
  exact ⟨b,e.symm⟩

theorem firstPair (F:Matrix3) (k:T) (A:Active (F k)) (N:v≠c)
    (W:∀m:T,F k m=c ∨ F k m=v):1≤count F k v ∧ count F k v+count F k c=3:=by
  obtain ⟨a,b,B⟩:=A
  have H:∃a:T,F k a=v:=by
    rcases W a with E|E
    · rcases W b with L|L
      · exact False.elim (B (E.trans L.symm))
      exact ⟨b,L⟩
    exact ⟨a,E⟩
  obtain ⟨a,E⟩:=H
  constructor
  · unfold count
    apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ a))
    exact (ite_eq_left E).ge
  rw [count,count,←sum_add_distrib]
  have B:∑_a:T,(1:ℕ)=3:=by simp [ZMod.card]
  apply Eq.trans _ B
  apply sum_congr rfl
  intro m _
  rcases W m with A|A <;> simp [A,N,N.symm]

theorem Sheet.six (D:Sheet z p i r) (G:Sheet z p l r) (li:l≠i)
    (X:4≤total (labels z p i r) c) (k:T):
    ∃a b:T,b≠a ∧ labels z p i r k a=c ∧ labels z p i r k b=c:=by
  let F:=labels z p i r
  obtain ⟨b,Y⟩:=G.heavy
  have U (k m:T):F k m≠b:=avoids G D li.symm Y k m
  have N:b≠c:=by
    rintro rfl
    have Q:total F b=0:=by
      unfold total count
      exact sum_eq_zero fun j _=>sum_eq_zero fun m _=>ite_eq_right (U j m)
    change 4≤total F b at X
    omega
  obtain ⟨v,vc,vb⟩:=other N
  obtain ⟨m,M⟩:=elsewhere G D li X vc
  have L:=G.shared D li.symm 0 m
  rw [M] at L
  have W (j t:T):F j t=c ∨ F j t=v:=by
    have H:=mem_univ (F j t)
    rw [three c v b vc.symm N.symm vb,mem_insert,mem_insert,mem_singleton] at H
    exact H.imp_right (fun P=>P.resolve_right (U j t))
  have A (j:T):=firstPair F j (D.live j) vc (W j)
  obtain ⟨a,d,ak,dk,da⟩:∃a d:T,a≠k ∧ d≠k ∧ d≠a:=
    (by decide:∀i:T,∃a d:T,a≠i ∧ d≠i ∧ d≠a) k
  change total F v≤3 at L
  rw [total,three k a d ak.symm dk.symm da.symm,sum_insert (by simp [ak.symm,dk.symm]),
    sum_insert (by simp [da.symm]),sum_singleton] at L
  have C:1<count F k c:=by
    have:=A a
    have:=A d
    have:=A k
    omega
  rw [count,←card_filter] at C
  obtain ⟨a,ha,b,hb,N⟩:=one_lt_card.mp C
  exact ⟨a,b,N.symm,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩

#print axioms Sheet.six

end Sixth

end Torus.Pencil.Trio.Reach
