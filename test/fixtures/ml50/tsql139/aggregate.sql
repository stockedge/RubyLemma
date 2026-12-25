CREATE PROCEDURE #aggregate
  @tag varchar(8), @mills int, @abort bit, @fail bit
AS
BEGIN
  SET NOCOUNT ON;
  IF @abort = 1 SET XACT_ABORT ON ELSE SET XACT_ABORT OFF;
  DECLARE @ci int = CASE WHEN @tag COLLATE Latin1_General_100_CI_AS = 'A' THEN 1
                         WHEN @tag COLLATE Latin1_General_100_CI_AS <> 'A' THEN 0 ELSE -1 END;
  DECLARE @cs int = CASE WHEN @tag COLLATE Latin1_General_100_CS_AS = 'A' THEN 1
                         WHEN @tag COLLATE Latin1_General_100_CS_AS <> 'A' THEN 0 ELSE -1 END;
  DECLARE @amount decimal(12,3) = CAST(@mills AS decimal(14,3)) / 1000;
  DECLARE @cents int = CONVERT(int, ROUND(@amount, 2) * 100);
  DECLARE @state int = 0, @code int = 0;
  BEGIN TRY
    BEGIN TRANSACTION;
    INSERT #ledger VALUES (1, CASE WHEN @ci = 1 THEN ISNULL(@cents, 0) ELSE 0 END);
    IF @fail = 1 INSERT #ledger VALUES (0, 999);
    COMMIT TRANSACTION;
  END TRY
  BEGIN CATCH
    SET @state = XACT_STATE();
    SET @code = ERROR_NUMBER();
    IF @state <> 0 ROLLBACK TRANSACTION;
  END CATCH;
  SELECT @ci, @cs, ISNULL(CONVERT(varchar(16), @cents), 'N'),
         @code, @state, COUNT(*), SUM(cents), XACT_STATE() FROM #ledger;
END;
