import TorusFiveShrinkAll
namespace Torus.Pencil.Ternary
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
open Torus.Pencil.Trio.Deeper
variable {u v w:ℕ→ℤ} {m:ℕ}


def partialColumns (m n:ℕ) (S:Finset ℕ) (w:ℕ→ℤ) :=
  S⊆range m ∧ Cap m n (fun i:S=>((i.val:ℤ),w i.val))

theorem erasure {b:ℕ} (h:columns m (b*n) z) {c:ℤ} {S:Finset ℕ}
    (sub:S⊆range m) (eq:∀i∈S,z i=c+(b:ℤ)*w i) : partialColumns m n S w:=by
  refine ⟨sub,?_⟩
  intro i j k ij ik jk L
  obtain ⟨r,s,t,u,e,f,g,l⟩:=L
  apply h _ (mem_range.mp (sub i.property)) _ (mem_range.mp (sub j.property))
    _ (mem_range.mp (sub k.property)) (fun e=>ij (Subtype.ext e)) (fun e=>ik (Subtype.ext e))
    (fun e=>jk (Subtype.ext e))
  refine ⟨r,s,t,b*u,e,?_,g,?_⟩
  · simp only [eq _ i.property,eq _ j.property,add_sub_add_left_eq_sub,←mul_sub,Nat.cast_mul]
    rw [mul_left_comm r]
    exact f.mul_left'
  simp only [eq _ i.property,eq _ k.property,add_sub_add_left_eq_sub,←mul_sub,Nat.cast_mul]
  rw [mul_left_comm s]
  exact l.mul_left'

theorem partialColumns.has {S:Finset ℕ} (h:partialColumns m n S w)
    (hm:1<m) (hn:0<n) {k:ℕ} (e:k≤S.card) : HasSet m n k:=by
  obtain ⟨B,sub,f⟩:=le_card_iff_exists_subset_card.mp e
  let j:Fin k → S := fun i=>⟨((equivFinOfCardEq f).symm i).val,sub ((equivFinOfCardEq f).symm i).property⟩
  have inj:Function.Injective j:=fun _ _ e=>(equivFinOfCardEq f).symm.injective
    (Subtype.ext (congrArg (fun s:S=>s.val) e))
  apply (hasSet_iff hm hn).mpr
  exact ⟨fun i=>((↑(j i).val:ℤ),w (j i).val),fun i l t il it lt=>
    h.2 _ _ _ (inj.ne il) (inj.ne it) (inj.ne lt)⟩

theorem twenty_six (h:Feasible 3 (a+6) (2*(a+6)+1) z) :
    ∃ S:Finset ℕ, ∃w:ℕ→ℤ, partialColumns (3^(a+6)) (27*3^(a+6)) S w ∧
      26*3^(a+3)≤S.card:=by
  have B:=last_four h
  rw [show a+6-4=a+2 by omega] at B
  obtain ⟨c,m⟩:=first_narrow (a:=0) (d:=a) (by rwa [zero_add]) (by rwa [zero_add]) (z:=z)
  rw [zero_add] at m
  let S:Finset ℕ:=(range (3^(a+6))).filter (fun x=>z x≡c [ZMOD (3:ℤ)^(a+3)])
  let w (x:ℕ):=(z x-c)/(3:ℤ)^(a+3)
  refine ⟨S,w,?_,m⟩
  apply erasure (z:=fun x=>3*z x) (c:=3*c) (b:=3^(a+4)) _ (filter_subset _ _)
  · intro i hi
    have d: (3:ℤ)^(a+3)∣z i-c:=Int.modEq_iff_dvd.mp (mem_filter.mp hi).2.symm
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ',mul_assoc,show w i=_ from rfl,Int.mul_ediv_cancel' d]
    ring
  rw [show 3^(a+4)*(27*3^(a+6))=3^(2*(a+6)+1) by
    rw [show 27=(3:ℕ)^3 by decide,←pow_add,←pow_add];congr 1;omega]
  exact h.free

#print axioms twenty_six

end Torus.Pencil.Ternary
