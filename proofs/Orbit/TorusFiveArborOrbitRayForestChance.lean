import TorusFiveArborOrbitRayForestTree
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

variable {G:Route α h} {s:Time α h} {x y:α} {i j:Fin h} {I J:Finset (Fin h)}

variable [DecidableEq α] [Fintype α] [NeZero h]

theorem birth (x:α) (H:n<h):
    chance (fun s:Time α h=>(s x).val=n)=1/(h:ℚ):=by
  have E:chance (fun s:Time α h=>(s x).val=n)=chance (fun s:Time α h=>s x=⟨n,H⟩):=
    chance_iff (fun _=>⟨fun E=>Fin.ext E,fun T=>congrArg Fin.val T⟩)
  rw [E,chance_eq,Fintype.card_fin]

theorem chance_hit (G:Route α h) (x:α) (i:Fin h) (H:n<h):
    chance (fun s=>¬hit G s n x i)=
      1-(chance (fun s=>chosen G s n (G.go i x) (skip i))+1/(h:ℚ)):=by
  rw [chance_not]
  unfold hit
  rw [chance_add,birth _ H]
  exact fun _ X E=>(wins X).ne E

theorem chance_children (S:split G n x I) (H:n<h):
    chance (fun s=>(s x).val=n ∧ ∀i∈I,¬hit G s n x i)=
      1/(h:ℚ)*∏i∈I,chance (fun s=>¬hit G s n x i):=by
  let V:=fun i=>branch G n (G.go i x) (skip i)
  let W:=fun i s=>¬hit G s n x i
  have R:∀i∈I,Reads (W i) (V i):=fun i _=>hit_reads _ _ _ _
  have E:=(reads_at x (fun y:Fin h=>y.val=n)).independent (Reads.all R) S.root
  rw [chance_all _ _ _ R S.2,birth x H] at E
  exact E

omit [NeZero h] in
theorem chance_next (G:Route α h) (x:α) (I:Finset (Fin h)) (n:ℕ):
    chance (fun s=>chosen G s (n+1) x I)=chance (fun s=>chosen G s n x I)+
      chance (fun s=>(s x).val=n ∧ ∀i∈I,¬hit G s n x i):=by
  simp only [chosen]
  apply chance_add
  exact fun _ X Y=>(wins X).ne Y.1

theorem chance_exact (H:n≤h) (L:tree G n x (skip i)):
    chance (fun s=>chosen G s n x (skip i))=chanceAt h n:=by
  induction n generalizing x i with
  | zero=>rw [chanceAt];simp only [chosen,chance_false]
  | succ n ih=>
    have C:=ih (by omega) (shorter L)
    rw [tree] at L
    rw [chance_next,C,chance_children L.1 H,chanceAt]
    have B (j) (J:j∈skip i):chance (fun s=>¬hit G s n x j)=1-(chanceAt h n+1/(h:ℚ)):=by
      rw [chance_hit _ _ _ H,ih (by omega) (L.2 j J)]
    rw [prod_congr rfl B,prod_const,skip_count]

end
end Torus.Duplex.Forest
