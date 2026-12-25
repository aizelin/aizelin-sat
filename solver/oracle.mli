(** Moteur de recherche CDCL (non fiable) : il propose, le noyau vérifié contrôle et décide.

    Littéraux au format DIMACS (entiers non nuls), identifiants de clauses entiers.
    La trace de l'oracle ne change que par {!event} : répondre n'affecte rien. *)

type t

type answer =
  | Unit of int * int
      (** (clause, littéral) : tous les autres littéraux de la clause sont faux, celui-ci est libre. *)
  | Decide of int  (** Littéral libre à décider. *)
  | Conflict of int * int list * int list * int
      (** (clause falsifiée, clause apprise, indices LRAT, niveau de retour).
          Au niveau 0 la clause apprise est vide. *)
  | Restart of int list
      (** Redémarrer et oublier ces clauses apprises ; refusé si l'une est d'entrée ou raison d'une affectation
          du niveau 0. *)
  | Stop  (** Plus rien à proposer : toute variable présente dans une clause est affectée. *)

type event =
  | Assign of int * int * int option  (** littéral, niveau, clause raison ([None] : décision) *)
  | Backjump of int  (** Garder les affectations de niveau <= n. *)
  | Learn of int * int list
      (** (identifiant, littéraux sans doublon) ; aussi pour chaque clause d'entrée au départ. *)
  | Reject  (** La dernière réponse a été refusée ; les événements du repli suivent. *)

val create : deletion:bool -> nvars:int -> t
(** Variables [1..nvars] ; une variable plus grande vue ensuite agrandit les tables.
    [deletion] : oublier des clauses apprises aux redémarrages ; sinon [next] répond toujours [Restart []]. *)

val next : t -> answer
val event : t -> event -> unit

val stats : t -> (string * int) list
(** [conflicts], [decisions], [propagations], [restarts], [rejects], [deleted]. *)
