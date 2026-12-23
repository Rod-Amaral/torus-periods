import TorusFiveArborOrbitRayForestDecay
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

variable {G:Route α h} {s:Time α h} {x y:α} {i j:Fin h} {I J:Finset (Fin h)}

variable {t l:ℕ}

abbrev Sample (α:Type) (h t:ℕ):=Fin t → Time α h

def blank (G:Route α h) (n:ℕ) (f:Sample α h t) (x:α):Prop:=
  ∀r,¬chosen G (f r) n x univ

def fails (G:Route α h) (n:ℕ) (x:α) (I:Finset (Fin h)) (f:Sample α h t):Prop:=
  blank G n f x ∧ ∀i∈I,blank G n f (G.go i x)

theorem fails_iff (G:Route α h) (n:ℕ) (x:α) (I:Finset (Fin h)) (f:Sample α h t):
    fails G n x I f ↔ ∀r,emptyAt G n x I (f r):=by
  constructor
  · intro E r
    exact ⟨E.1 r,fun i J=>E.2 i J r⟩
  intro E
  exact ⟨fun r=>(E r).1,fun i J r=>(E r).2 i J⟩

theorem tree_subset (L:tree G n x I) (B:J⊆I):tree G n x J:=by
  cases n with
  | zero=>trivial
  | succ n=>
    rw [tree] at L ⊢
    exact ⟨⟨fun i E=>L.1.1 i (B E),fun i E j H=>L.1.2 i (B E) j (B H)⟩,fun i E=>L.2 i (B E)⟩

structure Rate (h b a t:ℕ):Prop where
  size:2*(b+2)≤h
  room:steps (b+1)≤h
  trials:h≤a*b
  enough:t>0


variable [DecidableEq α] [Fintype α] [NeZero h]

theorem Rate.empty (Z:Rate h b a t) (L:tree G (steps (b+1)+1) x I):
    chance (emptyAt G (steps (b+1)) x I)≤(gap h b)^I.card:=by
  have E:=chance_many Z.size Z.room
  apply chance_empty L Z.room
  rw [Nat.cast_add,Nat.cast_one,add_div] at E
  unfold gap
  linarith

theorem Rate.failure (Z:Rate h b a t) (L:tree G (steps (b+1)+1) x I) (B:k≤t*I.card):
    chance (fails (t:=a*t) G (steps (b+1)) x I)≤1/(2:ℚ)^k:=by
  rw [chance_iff (fails_iff G (steps (b+1)) x I),repeat_chance,Fintype.card_fin]
  have E:=pow_le_pow_left₀ (chance_nonneg _) (Z.empty L) (a*t)
  have D:=Z.size
  exact E.trans (decay (by omega) (by omega) Z.trials B)

end
end Torus.Duplex.Forest
