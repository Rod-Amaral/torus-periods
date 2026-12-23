import TorusFiveFairCost
namespace Torus.Duplex.Fair
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod 3} {x y:ZMod 2}

open Tall
variable {F:Board a b t} {T:Finset (Fin t)}

def Board.holds (F:Board a b t) (x:ZMod 2) (T:Finset (Fin t)) (m:ℕ) :=
  ∀ i ∈ T, ∀ u, ∀ j ∈ T, ∀ v, F.h (i,x,u) ≡ F.h (j,x,v) [ZMOD m]

theorem cut (hs:F.holds x T m) {ι:Type} (f:ι→Fin t) (hf:Function.Injective f)
    (ht:∀ i, f i ∈ T) {r:ℕ} (em:r*m=3^(b+1)) :
    let G (i:ι × ZMod 3) := loc i.2 (F.h (f i.1,x,i.2)/m)
    ∀ i j k, i≠j → i≠k → j≠k → Line 3 r (G i) (G j) (G k) →
      i.1≠j.1 ∧ i.1≠k.1 ∧ j.1≠k.1 := by
  intro G i j k ij ik jk L
  let g (i:ι × ZMod 3) : Ix t := (f i.1,x,i.2)
  have ig : Function.Injective g := fun i j h =>
    Prod.ext (hf (Prod.mk.inj h).1) (Prod.mk.inj (Prod.mk.inj h).2).2
  have H := raise (hs _ (ht j.1) j.2 _ (ht i.1) i.2) (hs _ (ht k.1) k.2 _ (ht i.1) i.2) L
  rw [mul_comm m r,em] at H
  obtain ⟨d,e,l⟩ := F.ok (g i) (g j) (g k) (ig.ne ij) (ig.ne ik) (ig.ne jk)
    (vertical x _ _ _) H
  exact ⟨fun h => d (congrArg f h),fun h => e (congrArg f h),fun h => l (congrArg f h)⟩

theorem leaf (hs:F.holds x T (3^b)) : T.card ≤ 1 := by
  by_contra! h
  obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp h
  let f (z:Fin 2) := if z = 0 then i else j
  have inj : Function.Injective f := by
    intro a b e
    unfold f at e
    split at e <;> split at e <;> omega
  have mem (z) : f z ∈ T := by unfold f;split <;> assumption
  have C := cut hs f inj mem (r:=3) (pow_succ' 3 b).symm
  have H := at_most_four (fun i:Fin 2 × ZMod 3 => loc i.2 (F.h (f i.1,x,i.2)/(3^b:ℕ))) (by
    intro i j k ij ik jk L
    obtain ⟨u,v,w⟩ := C i j k ij ik jk L
    omega)
  simp at H

def Board.next (F:Board a b t) (x:ZMod 2) (m:ℕ) (i:Fin t) : ZMod 3 :=
  ↑(F.h (i,x,0)/m)

theorem one_more (hs:F.holds x T (3^k)) (big:3≤T.card) (lt:k<b) (i:Fin t) (h:i∈T)
    (u:ZMod 3) : (↑(F.h (i,x,u)/(3^k:ℕ)):ZMod 3)=F.next x (3^k) i := by
  let e := (equivFinOfCardEq (s:=T) rfl).symm
  let f (l:Fin T.card) := (e l).val
  have hf : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
  have C := cut hs f hf (fun i => (e i).property) (r:=3^(b+1-k))
    (by rw [←pow_add,Nat.sub_add_cancel (by omega)])
  let ev := (ZMod.finEquiv 3)
  let G (l:Fin T.card × Fin (3^1)) := loc (ev l.2) (F.h (f l.1,x,ev l.2)/(3^k:ℕ))
  let g (l:Fin T.card × Fin (3^1)) := (l.1,ev l.2)
  have ig : Function.Injective g := fun _ _ he =>
    Prod.ext (Prod.mk.inj he).1 (ev.injective (Prod.mk.inj he).2)
  have H : Separate (3^1) (3^(b+1-k)) G := fun i j k ij ik jk =>
    C (g i) (g j) (g k) (ig.ne ij) (ig.ne ik) (ig.ne jk)
  have W := common_digit Nat.prime_three Nat.one_pos big H (e.symm ⟨i,h⟩)
    (ev.symm 0) (ev.symm u)
  rw [←ZMod.intCast_eq_intCast_iff] at W
  simpa [G,loc,f,Board.next] using W

#print axioms one_more
end Torus.Duplex.Fair
