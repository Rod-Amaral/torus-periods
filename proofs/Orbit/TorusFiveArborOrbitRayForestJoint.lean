import TorusFiveArborOrbitRayForestChance
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

variable {G:Route α h} {s:Time α h} {x y:α} {i j:Fin h} {I J:Finset (Fin h)}

def miss (G:Route α h) (n:ℕ) (x:α) (i y:Fin h) (s:Time α h):Prop:=
  ¬(chosen G s n (G.go i x) (skip i) ∧ s (G.go i x)≠y)

def emptyAt (G:Route α h) (n:ℕ) (x:α) (I:Finset (Fin h)) (s:Time α h):Prop:=
  ¬chosen G s n x univ ∧ ∀i∈I,¬chosen G s n (G.go i x) univ

theorem miss_reads (G:Route α h) (n:ℕ) (x:α) (i y:Fin h):
    Reads (miss G n x i y) (branch G n (G.go i x) (skip i)):=by
  apply Reads.negate
  apply (reads _ _ _ _).and'
  intro f g E
  exact iff_of_eq (congrArg (fun z=>z≠y) (E _ (home G _ _ _)))

theorem miss_empty (V:emptyAt G n x I s):∀i∈I,miss G n x i (s x) s:=
  fun i J H=>(decide_pair H.1 H.2).elim V.1 (V.2 i J)


variable [DecidableEq α] [Fintype α] [NeZero h]

theorem chance_miss (L:tree G n (G.go i x) (skip i)) (H:n≤h) (y:Fin h):
    chance (miss G n x i y)≤1-chanceAt h n+1/(h:ℚ):=by
  let V:=fun s=>chosen G s n (G.go i x) (skip i)
  let W:=fun s:Time α h=>s (G.go i x)=y
  have E:chance V=chanceAt h n:=chance_exact H L
  have B:chance W=1/(h:ℚ):=by unfold W;rw [chance_eq,Fintype.card_fin]
  have C:chance (fun s=>V s ∧ W s)≤chance W:=chance_mono fun _ X=>X.2
  have J:chance V=chance (fun s=>V s ∧ W s)+chance (fun s=>V s ∧ ¬W s):=by
    rw [←chance_add (fun _ A B=>B.2 A.2)]
    exact chance_iff (fun _=>by tauto)
  unfold miss
  rw [chance_not]
  change 1-chance (fun s=>V s ∧ ¬W s)≤_
  linarith

theorem chance_empty (L:tree G (n+1) x I) (H:n≤h) (c:ℚ)
    (B:1-chanceAt h n+1/(h:ℚ)≤c):chance (emptyAt G n x I)≤c^I.card:=by
  rw [tree] at L
  let V:=fun i=>branch G n (G.go i x) (skip i)
  have R (y:Fin h):∀i∈I,Reads (miss G n x i y) (V i):=fun _ _=>miss_reads _ _ _ _ _
  apply chance_cond _ x _ (fun y s=>∀i∈I,miss G n x i y s) (fun _=>miss_empty)
  · intro y
    apply (Reads.all (R y)).mono
    rintro a ⟨i,J,K⟩ E
    exact L.1.1 i J (show x∈V i from (show a=x from E) ▸ K)
  intro y
  rw [chance_all I (fun i=>miss G n x i y) V (R y) L.1.2,←prod_const]
  exact prod_le_prod₀ (fun _ _=>chance_nonneg _) (fun i J=>(chance_miss (L.2 i J) H y).trans B)

end
end Torus.Duplex.Forest
