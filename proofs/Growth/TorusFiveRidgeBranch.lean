import TorusFiveRidgeLift
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

open Tall
variable {F:Board q a b t} {T:Finset (Fin t)}

def Board.holds (F:Board q a b t) (x:ZMod 2) (T:Finset (Fin t)) (m:ℕ) :=
  ∀ i ∈ T, ∀ u, ∀ j ∈ T, ∀ v, F.h (i,x,u) ≡ F.h (j,x,v) [ZMOD m]

theorem cut (hs:F.holds x T m) {ι:Type} (f:ι→Fin t) (hf:Function.Injective f)
    (ht:∀ i, f i ∈ T) {r:ℕ} (em:r*m=q^(b+1)) :
    let G (i:ι × ZMod q) := loc i.2 (F.h (f i.1,x,i.2)/m)
    ∀ i j k, i≠j → i≠k → j≠k → Line q r (G i) (G j) (G k) →
      i.1≠j.1 ∧ i.1≠k.1 ∧ j.1≠k.1 := by
  intro G i j k ij ik jk L
  let g (i:ι × ZMod q) : Ix q t := (f i.1,x,i.2)
  have ig : Function.Injective g := fun i j h =>
    Prod.ext (hf (Prod.mk.inj h).1) (Prod.mk.inj (Prod.mk.inj h).2).2
  have H := Fair.raise (hs _ (ht j.1) j.2 _ (ht i.1) i.2) (hs _ (ht k.1) k.2 _ (ht i.1) i.2) L
  rw [mul_comm m r,em] at H
  obtain ⟨d,e,l⟩ := F.ok (g i) (g j) (g k) (ig.ne ij) (ig.ne ik) (ig.ne jk)
    (vertical x _ _ _) H
  exact ⟨fun h => d (congrArg f h),fun h => e (congrArg f h),fun h => l (congrArg f h)⟩

variable [Fact q.Prime]

theorem leaf (odd:2<q) (hs:F.holds x T (q^b)) : T.card ≤ 1 := by
  by_contra! h
  obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp h
  let f (z:Fin 2) := if z = 0 then i else j
  have inj : Function.Injective f := by
    intro a b e
    unfold f at e
    split at e <;> split at e <;> omega
  have mem (z) : f z ∈ T := by unfold f;split <;> assumption
  have C := cut hs f inj mem (r:=q) (pow_succ' q b).symm
  have H := cap_size odd (fun i:Fin 2 × ZMod q => loc i.2 (F.h (f i.1,x,i.2)/(q^b:ℕ))) (by
    intro i j k ij ik jk L
    obtain ⟨u,v,w⟩ := C i j k ij ik jk L
    omega)
  simp only [Fintype.card_prod,Fintype.card_fin,ZMod.card] at H
  omega

def Board.next (F:Board q a b t) (x:ZMod 2) (m:ℕ) (i:Fin t) : ZMod q :=
  ↑(F.h (i,x,0)/m)

theorem one_more (hs:F.holds x T (q^k)) (big:3≤T.card) (lt:k<b) (i:Fin t) (h:i∈T)
    (u:ZMod q) : (↑(F.h (i,x,u)/(q^k:ℕ)):ZMod q)=F.next x (q^k) i := by
  let e := (equivFinOfCardEq (s:=T) rfl).symm
  let f (l:Fin T.card) := (e l).val
  have hf : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
  have C := cut hs f hf (fun i => (e i).property) (r:=q^(b+1-k))
    (by rw [←pow_add,Nat.sub_add_cancel (by omega)])
  let ev : Fin (q^1) ≃ ZMod q := (finCongr (pow_one q)).trans (ZMod.finEquiv q)
  let G (l:Fin T.card × Fin (q^1)) := loc (ev l.2) (F.h (f l.1,x,ev l.2)/(q^k:ℕ))
  let g (l:Fin T.card × Fin (q^1)) := (l.1,ev l.2)
  have ig : Function.Injective g := fun _ _ he =>
    Prod.ext (Prod.mk.inj he).1 (ev.injective (Prod.mk.inj he).2)
  have H : Separate (q^1) (q^(b+1-k)) G := by
    intro i j k ij ik jk L
    conv at L => arg 1; rw [pow_one]
    exact C (g i) (g j) (g k) (ig.ne ij) (ig.ne ik) (ig.ne jk) L
  have W := common_digit (Fact.out:q.Prime) Nat.one_pos big H (e.symm ⟨i,h⟩)
    (ev.symm 0) (ev.symm u)
  rw [←ZMod.intCast_eq_intCast_iff] at W
  simpa [G,loc,f,Board.next] using W

#print axioms one_more
end Torus.Duplex.Ridge
