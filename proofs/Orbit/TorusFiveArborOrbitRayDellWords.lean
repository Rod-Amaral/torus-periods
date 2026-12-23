import TorusFiveArborOrbitRayDellSeed
namespace Torus.Duplex.Dell
open Finset Forest
open scoped Classical
noncomputable section
variable {α β K L:Type} {n m k h d r a b q:ℕ}

def words (h:ℕ):ℕ → Finset (Word h)
  | 0=>{[]}
  | m+1=>insert [] (univ.biUnion fun i:Fin h=>(words h m).image (List.cons i))

theorem words_mem {w:Word h}:w∈words h m ↔ w.length≤m:=by
  induction m generalizing w with
  | zero=>simp [words]
  | succ m ih=>
    cases w with
    | nil=>simp [words]
    | cons i w=>
      rw [words,mem_insert,mem_biUnion]
      constructor
      · rintro (V|⟨j,_,T⟩)
        · contradiction
        obtain ⟨v,C,E⟩:=mem_image.mp T
        obtain ⟨rfl,rfl⟩:=List.cons.inj E
        simpa using ih.mp C
      intro N
      exact .inr ⟨i,mem_univ _,mem_image.mpr ⟨w,ih.mpr (by simpa using N),rfl⟩⟩

theorem words_bound (h m:ℕ):(words h m).card≤(h+1)^m:=by
  induction m with
  | zero=>simp [words]
  | succ m ih=>
    rw [words,pow_succ',add_mul,one_mul]
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add _ (show 1≤(h+1)^m by have :=(show 0<(h+1)^m by positivity);omega)
    have L:=Dusk.gather univ (fun i:Fin h=>(words h m).image (List.cons i))
      ((h+1)^m) (fun _ _=>card_image_le.trans ih)
    rw [card_univ,Fintype.card_fin] at L
    exact L

end
end Torus.Duplex.Dell
